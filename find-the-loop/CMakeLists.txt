cmake_minimum_required(VERSION 3.10)
project(find-the-loop LANGUAGES CXX)

set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

add_executable(loopfinder main.cpp)

add_custom_command(OUTPUT nonexistent_file COMMAND cmake -E echo)

set(proj ${PROJECT_SOURCE_DIR})
set(all_samples "")

file(GLOB sample_files "samples/*.txt")
foreach(sample_file ${sample_files})
    get_filename_component(sample_name ${sample_file} NAME_WE)
    message(STATUS "Found example `${sample_name}`")

    add_custom_command(
        OUTPUT ${proj}/img/${sample_name}.svg
        COMMAND $<TARGET_FILE:loopfinder> < ${sample_file} > ${sample_name}.dot
        COMMAND dot -Tsvg -o ${proj}/img/${sample_name}.svg ${sample_name}.dot
        DEPENDS ${sample_file} nonexistent_file
    )
    set(all_samples ${all_samples} ${proj}/img/${sample_name}.svg)
    add_custom_target(draw-${sample_name} DEPENDS ${proj}/img/${sample_name}.svg)
endforeach()
add_custom_target(draw-all DEPENDS ${all_samples})
