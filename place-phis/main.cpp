#include <cassert>
#include <cstdio>
#include <iostream>
#include <ostream>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <memory>

struct indent { size_t i; indent(size_t i) :i(i) {} };
std::ostream& operator<<(std::ostream &o, indent ind) { for (size_t i = 0; i < ind.i; ++i) o << "    "; return o; }


struct BasicBlock {
    std::string name;
    std::vector<BasicBlock*> targets;
    std::vector<BasicBlock*> preds;

    bool hasVar = false, hasPhi = false;

    std::unordered_set<BasicBlock*> dom;
    BasicBlock *idom = nullptr;
    size_t level = -1;

    std::vector<BasicBlock*> djtreeSuccessors;
    bool visitedByPhiPlacer = false;

    BasicBlock(std::string name) :name(name) {}

    bool isDomBy(BasicBlock *block) {
        return dom.count(block);
    }
    bool isSDomBy(BasicBlock *block) {
        return block != this && isDomBy(block);
    }
};


struct Function {
    std::unordered_map<std::string, std::unique_ptr<BasicBlock>> blocks;
    
    BasicBlock *findOrCreateBlock(const std::string &name) {
        if (!blocks.count(name))
            blocks[name] = std::make_unique<BasicBlock>(name);
        return blocks[name].get();
    }

    void addEdge(const std::string &from, const std::string &to) {
        auto b_from = findOrCreateBlock(from);
        auto b_to = findOrCreateBlock(to);
        b_from->targets.push_back(b_to);
        b_to->preds.push_back(b_from);
    }

    BasicBlock *entry() {
        return findOrCreateBlock("start");
    }

    void dumpControlFlowDot(std::ostream &os) {
        os << indent(1) << "digraph func {\n";
        for (auto &[name, block] : blocks) {
            os << indent(2) << "v" << name << "[label=\"" << name
                << (block->hasVar ? " [var]" : "") << (block->hasPhi ? " [phi]" : "") << "\"];\n";
            for (auto to : block->targets)
                os << indent(2) << "v" << name << " -> v"<< to->name << ";\n";
        }
        os << indent(1) << "}\n";
    }

    void dumbDominatorSearch() {
        for (auto &[name, i] : blocks) {
            if (i.get() == entry()) continue;
            for (auto &[_, j] : blocks)
                i->dom.insert(j.get());
        }
        entry()->dom.insert(entry());
        bool changes = true;
        while (changes) {
            changes = false;
            for (auto &[name, blk] : blocks) {
                if (blk.get() == entry()) continue;
                std::unordered_set<BasicBlock*> newDom = (*blk->preds.begin())->dom;
                for (auto it = newDom.begin(); it != newDom.end(); ) {
                    auto n = std::next(it);
                    bool del = false;
                    for (auto pred : blk->preds) {
                        if (!pred->dom.count(*it)) {
                            del = true;
                            break;
                        }
                    }
                    if (del)
                        newDom.erase(it);
                    it = n;
                }
                newDom.insert(blk.get());
                if (newDom.size() != blk->dom.size()) {
                    changes = true;
                    blk->dom = newDom;
                }
            }
        }
    }

    void m_assignDomTreeLevels(BasicBlock *blk) {
        if (blk->level != -1) return;
        if (blk->idom)
            m_assignDomTreeLevels(blk->idom);
        blk->level = blk->idom ? blk->idom->level + 1 : 0;
    }

    void dumbIDomSearch() {
        for (auto &[name, blk] : blocks) {
            for (auto candidate : blk->dom) {
                if (candidate == blk.get()) continue;
                for (auto it : blk->dom)
                    if(it != blk.get() && it->isSDomBy(candidate)) { goto not_idom; }
                blk->idom = candidate;
                break;
                not_idom: continue;
            }
        }
        for (auto &[name, blk] : blocks)
            m_assignDomTreeLevels(blk.get());
    }

    void dumpDominators(std::ostream &os) {
        for (auto &[name, blk] : blocks) {
            os << indent(1) << "%" << name << " is dominated by";
            for (auto i : blk->dom)
                os << " %" << i->name;
            os << ", idom = %" << (blk->idom ? blk->idom->name : "(none)") << " level = " << blk->level << '\n';
        }
    }

    void genDJTree() {
        for (auto &[_, blk] : blocks) {
            if (blk->idom)
                blk->idom->djtreeSuccessors.push_back(blk.get());
            for (auto to : blk->targets)
                if (!to->isSDomBy(blk.get()))
                    blk->djtreeSuccessors.push_back(to);
        }
    }

    struct m_BlockLevelComparator {
        bool operator() (BasicBlock *a, BasicBlock *b) const {
            return a->level > b->level || (a->level == b->level && a < b);
        }
    };

    using m_LevelSortedBlockSet = std::set<BasicBlock*, m_BlockLevelComparator>;

    void m_phis_visit(BasicBlock *curRoot, BasicBlock *node, m_LevelSortedBlockSet &set) {
        if (node->visitedByPhiPlacer)
            return;
        node->visitedByPhiPlacer = true;
        std::cerr << indent(1) << "visit " << node->name << " root = " << curRoot->name << "\n";
        for (auto to : node->djtreeSuccessors) {
            if (!to->isSDomBy(node)) {
                std::cerr << indent(2) << "j-edge " << node->name << " -> " << to->name << " root " << curRoot->name << "\n";
                // J-edge
                if (to->level <= curRoot->level && !to->hasPhi) {
                    // non-backwards J-edge!
                    to->hasPhi = true;
                    set.insert(to);
                }
            } else {
                std::cerr << indent(2) << "d-edge " << node->name << " -> " << to->name << "\n";
                // D-edge
                m_phis_visit(curRoot, to, set);
            }
        }
    }

    void placePhis() {
        m_LevelSortedBlockSet nodes;

        for (auto &[name, blk] : blocks)
            if (blk->hasVar) {
                std::cerr << indent(1) << "add " << blk->name << " as initial node\n";
                nodes.insert(blk.get());
            }

        while (!nodes.empty()) {
            auto cur = *nodes.begin();
            nodes.erase(nodes.begin());
            std::cerr << indent(1) << "take " << cur->name << " out\n";
            m_phis_visit(cur, cur, nodes);
        }
    }

    void m_fullReport_cfg(std::ostream &os) {
        for (auto &[_, block] : blocks) {
            os << indent(2) << "b" << block->name << " [fillcolor=\"";
            os << "#" << (block->hasVar ? "ff" : "d0") << (block->hasPhi ? "ff" : "d0") << "d0";
            os << "\", label=\""  << block->name << (block->hasVar ? " +v" : "") << (block->hasPhi ? " +φ" : "") << "\"];\n";
            for (auto i : block->targets)
                os << indent(2) << "b" << block->name << " -> b" << i->name << ";\n";
        }
    }

    void m_fullReport_djgraph(std::ostream &os) {
        for (auto &[_, block] : blocks) {
            os << indent(2) << "dj" << block->name << " [fillcolor=\"#d0d0d0\", label=\"" << block->name << "\"];";
            for (auto i : block->djtreeSuccessors) {
                os << indent(2) << "dj" << block->name << " -> dj" << i->name << " [";
                if (i->isSDomBy(block.get())) {
                } else {
                    os << "color=gray, style=dashed, constraint=false";
                }
                os << "];\n";
            }
        }
        
    }

    void fullReport(std::ostream &os) {
        os << "digraph report {\n";
        os << indent(1) << "graph [fontname = \"monospace\"]\n";
        os << indent(1) << "node [fontname = \"monospace\", shape=box, style=filled]\n";
        os << indent(1) << "edge [fontname = \"monospace\"]\n";
        os << indent(1) << "subgraph cluster_blocks {\n";
        os << indent(2) << "graph [label=\"Control flow graph\", peripheries=0];\n";
        m_fullReport_cfg(os);
        os << indent(1) << "}\n";
        os << indent(1) << "subgraph cluster_looptree {\n";
        os << indent(2) << "graph [label=\"DJ-graph\", peripheries=0];\n";
        m_fullReport_djgraph(os);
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
        else if (ch == '\n' || ch == EOF || ch == '{') {
            ungetc(ch, stdin);
            break;
        } else { std::cerr << "Unexpected char `" << ch << "`\n"; exit(-1); }
        skipws();
    }

    reqch('{');
    std::string name;
    while (1) {
        name = getname();
        func.blocks[name]->hasVar = true;
        int ch = getchar();
        skipws();
        if (ch == ',') continue;
        else if (ch == '}' || ch == '\n' || ch == EOF) break;
    }

    std::cerr << "=> Block tree:\n";
    func.dumpControlFlowDot(std::cerr);

    func.dumbDominatorSearch();
    func.dumbIDomSearch();
    std::cerr << "=> Dominators:\n";
    func.dumpDominators(std::cerr);

    func.genDJTree();
    func.placePhis();
    func.fullReport(std::cout);
    
}
