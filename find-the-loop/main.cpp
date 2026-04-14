#include <cassert>
#include <cstdio>
#include <functional>
#include <iostream>
#include <ostream>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <memory>

struct indent { size_t i; indent(size_t i) :i(i) {} };
std::ostream& operator<<(std::ostream &o, indent ind) { for (size_t i = 0; i < ind.i; ++i) o << "    "; return o; }

enum BlockType {
    UNKNOWN, ENTRY, NONHEADER, SELF_LOOP, REDUCIBLE, IRREDUCIBLE
};

std::string_view blockType2str(BlockType type) {
    switch(type) {
        case UNKNOWN:       return "unknown";
        case ENTRY:         return "entry";
        case NONHEADER:     return "non-header";
        case SELF_LOOP:     return "loops to self";
        case REDUCIBLE:     return "header of reducible loop";
        case IRREDUCIBLE:   return "header of irreducible loop";
        default:            return "???";
    }
}

struct BasicBlock {
    std::string name;
    std::vector<BasicBlock*> targets;

    int tin = -1, tout = -1;

    // Back endges & non-back edges in DFST
    std::vector<BasicBlock*> backPreds;
    std::vector<BasicBlock*> nonBackPreds;

    BasicBlock* loopHeader = nullptr;
    std::vector<BasicBlock*> haveThisAsHeader;
    size_t loopIndex = -1;

    BlockType type = UNKNOWN;
    
    
    BasicBlock(std::string name) :name(name) {}

    bool isAncestorOf(BasicBlock* b) {
        assert(tin != -1); // order must be calculated by Function::genTimesAndOrder
        return tin <= b->tin && b->tin <= tout;
    }
};

struct BlockSet {

    using SetId = size_t;

    std::vector<BasicBlock*> &blocks;
    std::vector<size_t> dsuParent;

    BlockSet(std::vector<BasicBlock*> &blocks) :blocks(blocks) {
        dsuParent.resize(blocks.size());
for (size_t i = 0; i < blocks.size(); ++i)
            dsuParent[i] = i;
    }

    SetId setOf(SetId id) {
        if (dsuParent[id] == id)
            return id;
        return dsuParent[id] = setOf(dsuParent[id]);
    }

    SetId setOf(BasicBlock* blk) { return setOf(blk->tin); }

    BasicBlock* reprOf(BasicBlock *blk) { return blocks[setOf(blk)]; }

    void setReprOf(BasicBlock *blk, BasicBlock *repr) {
        blk = reprOf(blk), repr = reprOf(repr);
        dsuParent[blk->tin] = repr->tin;
    }

    void forAllInSet(SetId set, const std::function<void(BasicBlock*)> &func) {
        for (size_t i = 0; i < blocks.size(); ++i)
            if (setOf(i) == set)
                func(blocks[i]);
    }
};

struct Function {
    std::unordered_map<std::string, std::unique_ptr<BasicBlock>> blocks;
    std::vector<BasicBlock*> inOrder;
    
    BasicBlock *findOrCreateBlock(const std::string &name) {
        if (!blocks.count(name))
            blocks[name] = std::make_unique<BasicBlock>(name);
        return blocks[name].get();
    }

    void addEdge(const std::string &from, const std::string &to) {
        findOrCreateBlock(from)->targets.push_back(findOrCreateBlock(to));
    }

    BasicBlock *entry() {
        return findOrCreateBlock("start");
    }

    void m_genTimesAndOrder(BasicBlock *block, std::vector<BasicBlock*> &order, int &time) {
        if (block->tin != -1) return;
        order[time] = block;
        block->tin = time++;
        for (auto to : block->targets)
            m_genTimesAndOrder(to, order, time);
        block->tout = time - 1;
    }

    void genTimesAndOrder() {
        int time = 0;
        inOrder.resize(blocks.size());
        m_genTimesAndOrder(entry(), inOrder, time);
    }

    void genDFSTEdges() {
        for (auto block : inOrder) {
            block->loopHeader = block == entry() ? nullptr : entry();
            block->type = block == entry() ? ENTRY : NONHEADER;
            for (auto to : block->targets) {
                if (to->isAncestorOf(block))
                    to->backPreds.push_back(block);
                else
                    to->nonBackPreds.push_back(block);
            }
        }
    }

    void analyzeLoops() {

        // Contains sets, each set is a loop
        BlockSet loops(inOrder);

        for (size_t i = inOrder.size()-1; i != (size_t) -1; --i) {
            auto block = inOrder[i]; // aka ω

            // we can go down to each block there from this, and can go back
            // (due to them being backedges in DFST),
            std::unordered_set<BasicBlock*> loop;
            for (auto from : block->backPreds) {
                if (from != block) {
                    loops.forAllInSet(loops.setOf(from), [&loop](BasicBlock* bb){ loop.insert(bb); });
                } else {
                    block->type = SELF_LOOP;
                }
            }
            if (loop.empty())
                continue;
            block->type = REDUCIBLE;

            std::unordered_set<BasicBlock*> worklist = loop;
            while (!worklist.empty()) {
                auto x = *worklist.begin();
                worklist.erase(worklist.begin());
                for (auto y : x->nonBackPreds) {
                    auto r = loops.reprOf(y);
                    if (!block->isAncestorOf(r)) {
                        // y o -->--.
                        //           \          .
                        // ω o -~~~~> o x
                        //    `<~~~~--'
                        // we can enter loop from some side block
                        block->type = IRREDUCIBLE;
                        block->nonBackPreds.push_back(r);
                    } else if (!loop.count(r) && r != block) {
                        //     ,~> o ~>.
                        //    /    y    \       .
                        // ω o -~~~~~~~> o x
                        //    `<~~~~~~~~-'
                        loop.insert(r);
                        worklist.insert(r);
                    }
                }
            }
            for (auto i : loop) {
                i->loopHeader = block;
                loops.setReprOf(i, block);
            }
        }

        for (auto i : inOrder) {
            if (i->loopHeader)
                i->loopHeader->haveThisAsHeader.push_back(i);
        }
        // enumerate loops
        size_t idx = 1;
        for (auto i : inOrder) {
            if (!i->haveThisAsHeader.empty())
                i->loopIndex = idx++;
            else
                i->loopIndex = i->loopHeader ? i->loopHeader->loopIndex : 0;
        }
    }

    void dumpControlFlowDot(std::ostream &os) {
        os << "digraph func {\n";
        for (auto &[name, block] : blocks) {
            os << indent(1) << name << ";\n";
            for (auto to : block->targets) {
                os << indent(2) << name << " -> "<< to->name << ";\n";
            }
        }
        os << "}\n";
    }

    void dumpLoopTree(std::ostream &os, BasicBlock *block, size_t tab = 0) {
        os << indent(tab) << "%" << block->name << " : " << blockType2str(block->type) << " ->";
        for (auto i : block->targets)
            os << " %" << i->name;
        os << '\n';
        for (auto i : block->haveThisAsHeader) {
            dumpLoopTree(os, i, tab+1);
        }
    }

    void m_genColor(std::ostream &os, BasicBlock *block) {
        static const char *colors[] = {
            "#ffd0d0", "#d0ffd0", "#d0d0ff", "#ffffd0", "#d0ffff", "#ffd0ff"
        };
        size_t n_colors = sizeof(colors) / sizeof(colors[0]);
        os << colors[block->loopIndex % n_colors];
    }

    std::string_view m_dumpLogReportDot_marker(BlockType type) {
        switch(type) {
            case IRREDUCIBLE: return "irr. ";
            case REDUCIBLE: return "red. ";
            case SELF_LOOP: return "self. ";
            default: return "";
        }
    }

    void m_fullReport_cfg(std::ostream &os) {
        for (auto block : inOrder) {
            os << indent(2) << "b" << block->name << " [fillcolor=\"";
            m_genColor(std::cout, block);
            os << "\", label=\""  << m_dumpLogReportDot_marker(block->type) << block->name << "\"];\n";
        }
        for (auto block : inOrder)
             for (auto i : block->targets)
                os << indent(2) << "b" << block->name << " -> b" << i->name << ";\n";
    }

    void m_dumpLoopReportDot_tree(std::ostream &os, BasicBlock *block) {
        os << indent(2) << "t" << block->name << " [fillcolor=\"";
        m_genColor(std::cout, block);
        os << "\", label=\"" << m_dumpLogReportDot_marker(block->type) << block->name << "\"];\n";

        for (auto i : block->haveThisAsHeader) {
            m_dumpLoopReportDot_tree(os, i);
            os << indent(2) << "t" << block->name << " -> t" << i->name << ";\n";
        }
    }

    void dumpLoopReportDot(std::ostream &os) {
        os << "digraph report {\n";
        os << indent(1) << "graph [fontname = \"monospace\"]\n";
        os << indent(1) << "node [fontname = \"monospace\", shape=box, style=filled]\n";
        os << indent(1) << "edge [fontname = \"monospace\"]\n";
        os << indent(1) << "subgraph cluster_blocks {\n";
        os << indent(2) << "graph [label=\"Control flow graph\", peripheries=0];\n";
        m_fullReport_cfg(os);
        os << indent(1) << "}\n";
        os << indent(1) << "subgraph cluster_looptree {\n";
        os << indent(2) << "graph [label=\"Loop tree\", peripheries=0];\n";
        m_dumpLoopReportDot_tree(os, entry());
        os << indent(1) << "}\n";
        os << "}\n";
    }
};

//==============================================================================
// Input & output
//==============================================================================

void reqch(char ch) {
    int c = getchar();
    if (c != ch) {
        std::cerr << "Expected `" << ch << "`, got `" << (char) c << "`!\n";
        exit(-1);
    }
}

std::string getname() {
    std::string res = "";
    int c;
    while (true) {
        c = getchar();
        if (c == '}' || c == ',' || c == '{' || isspace(c) || c == EOF)
            break;
        res += c;
    }
    ungetc(c, stdin);
    return res;
}

void skipws() {
    int c;
    while (isspace(c = getchar()));
    ungetc(c, stdin);
}

int main() {
    Function func;
    std::string from, to;
    while (1) {
        skipws();
        reqch('{');
        from = getname();
        reqch(',');
        skipws();
        to = getname();
        reqch('}');
        func.addEdge(from, to);
        skipws();
        int ch = getchar();
        if (ch == ',') continue;
        else if (ch == EOF) break;
        else { std::cerr << "Unexpected char `" << ch << "`\n"; exit(-1); }
        skipws();
    }

    func.genTimesAndOrder();
    func.genDFSTEdges();
    func.analyzeLoops();

    std::cerr << "=> Block tree:\n";
    func.dumpLoopTree(std::cerr, func.entry());

    func.dumpLoopReportDot(std::cout);
}
