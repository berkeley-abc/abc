cmake_minimum_required(VERSION 3.10)

include(CMakeParseArguments)
include(CheckCCompilerFlag)
include(CheckCXXCompilerFlag)
# Generate compilation database compile_commands.json
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

# Default c++ standard used unless otherwise specified in target_compile_features.
set(CMAKE_CXX_STANDARD 17 CACHE STRING "the C++ standard to use for this project")
set(CMAKE_CXX_STANDARD_REQUIRED ON)

function(addprefix var prefix)
    foreach( s ${ARGN} )
        list(APPEND tmp "-I${s}")
    endforeach()
    set(${var} ${tmp} PARENT_SCOPE)
endfunction()

# filter out flags that are not appropriate for the compiler being used
function(target_compile_options_filtered target visibility)
    foreach( flag ${ARGN} )
        if( flag MATCHES "^-D.*" )
            target_compile_options( ${target} ${visibility} ${flag} )
        else()
            check_c_compiler_flag( ${flag} C_COMPILER_SUPPORTS__${flag} )
            if( C_COMPILER_SUPPORTS__${flag} )
                target_compile_options( ${target} ${visibility} $<$<COMPILE_LANGUAGE:C>:${flag}> )
            endif()

            check_cxx_compiler_flag( ${flag} CXX_COMPILER_SUPPORTS__${flag} )
            if( CXX_COMPILER_SUPPORTS__${flag} )
                target_compile_options( ${target} ${visibility} $<$<COMPILE_LANGUAGE:CXX>:${flag}>  )
            endif()
        endif()
    endforeach()
endfunction()

project(abc)

option(ABC_USE_NO_THREAD_LOCAL "Disable thread-local frame selection" OFF)
option(ABC_USE_STDIO_REDIRECT "Route output through the current ABC frame (experimental)" OFF)
if(ABC_USE_STDIO_REDIRECT AND NOT WIN32)
    # Preserve these files' feature selection ahead of the forced stdio include.
    set_property(SOURCE src/base/sn/snRead.c src/base/sn/snCom.c APPEND
        PROPERTY COMPILE_DEFINITIONS _POSIX_C_SOURCE=200809L)
endif()

if(READLINE_FOUND MATCHES TRUE)
    addprefix(ABC_READLINE_INCLUDES_FLAGS "-I" ${READLINE_INCLUDE})
    string(REPLACE ";" " " ABC_READLINE_INCLUDES_FLAGS "${ABC_READLINE_INCLUDES_FLAGS}")
    list(APPEND ABC_READLINE_FLAGS "ABC_READLINE_INCLUDES=${ABC_READLINE_INCLUDES_FLAGS}")

    string(REPLACE ";" " " ABC_READLINE_LIBRARIES_FLAGS "${READLINE_LIBRARIES}")
    list(APPEND ABC_READLINE_FLAGS "ABC_READLINE_LIBRARIES=${ABC_READLINE_LIBRARIES_FLAGS}")
elseif(READLINE_FOUND MATCHES FALSE)
    list(APPEND ABC_READLINE_FLAGS "ABC_USE_NO_READLINE=1")
endif()

if(ABC_USE_NAMESPACE)
    set(ABC_USE_NAMESPACE_FLAGS "ABC_USE_NAMESPACE=${ABC_USE_NAMESPACE}")
endif()

if(ABC_USE_NO_THREAD_LOCAL)
    set(ABC_USE_NO_THREAD_LOCAL_FLAGS "ABC_USE_NO_THREAD_LOCAL=1")
endif()

if( APPLE )
    set(make_env ${CMAKE_COMMAND} -E env SDKROOT=${CMAKE_OSX_SYSROOT})
endif()

# run make to extract compiler options, linker options and list of source files
execute_process(
  COMMAND
    ${make_env}
    make
        ${ABC_READLINE_FLAGS}
        ${ABC_USE_NAMESPACE_FLAGS}
        ${ABC_USE_NO_THREAD_LOCAL_FLAGS}
        ARCHFLAGS_EXE=${CMAKE_CURRENT_BINARY_DIR}/abc_arch_flags_program.exe
        ABC_MAKE_NO_DEPS=1
        ABC_USE_STDIO_REDIRECT=0
        CC=${CMAKE_C_COMPILER}
        CXX=${CMAKE_CXX_COMPILER}
        LD=${CMAKE_CXX_COMPILER}
        cmake_info
  WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR}
  OUTPUT_VARIABLE MAKE_OUTPUT
)

# extract options from make output
function(extract_var SEPARATOR DEST_VARIABLE MAKE_OUTPUT)
  string(REGEX MATCH "${SEPARATOR} .* ${SEPARATOR}" TMP "${MAKE_OUTPUT}")
  string(REGEX REPLACE "${SEPARATOR} (.*) ${SEPARATOR}" "\\1" TMP "${TMP}")

  separate_arguments(TMP)

  set(${DEST_VARIABLE} ${TMP} PARENT_SCOPE)
endfunction()

extract_var(SEPARATOR_SRC ABC_SRC ${MAKE_OUTPUT})
extract_var(SEPARATOR_LIBS ABC_LIBS ${MAKE_OUTPUT})
extract_var(SEPARATOR_CFLAGS ABC_CFLAGS ${MAKE_OUTPUT})
extract_var(SEPARATOR_CXXFLAGS ABC_CXXFLAGS ${MAKE_OUTPUT})

if(ABC_USE_NAMESPACE)
    # Ask CMake to select the C++ language explicitly for .c sources.
    if(POLICY CMP0119)
        cmake_policy(SET CMP0119 NEW)
    endif()
    set_source_files_properties(${ABC_SRC} PROPERTIES LANGUAGE CXX)
endif()

function(abc_properties target visibility)
    if(APPLE AND ABC_USE_NAMESPACE)
        target_compile_definitions(${target} PRIVATE ABC_USE_CHECKED_SPRINTF)
    endif()
    target_include_directories(${target} ${visibility} ${CMAKE_CURRENT_SOURCE_DIR}/src )
    target_compile_options_filtered(${target} ${visibility} ${ABC_CFLAGS} ${ABC_CXXFLAGS} -Wno-unused-but-set-variable )
    target_link_libraries(${target} ${visibility} ${ABC_LIBS})
    if(ABC_USE_STDIO_REDIRECT)
        if(MSVC)
            target_compile_options(${target} PRIVATE "/FI${CMAKE_CURRENT_SOURCE_DIR}/src/misc/util/abc_stdio.h")
        else()
            target_compile_options(${target} PRIVATE -include ${CMAKE_CURRENT_SOURCE_DIR}/src/misc/util/abc_stdio.h)
        endif()
    endif()
endfunction()

set(ABC_MAIN_SRC src/base/main/main.c)
list(REMOVE_ITEM ABC_SRC ${ABC_MAIN_SRC})

add_library(libabc EXCLUDE_FROM_ALL ${ABC_SRC})
abc_properties(libabc PUBLIC)
set_property(TARGET libabc PROPERTY OUTPUT_NAME abc)

add_executable(abc ${ABC_MAIN_SRC})
target_link_libraries(abc PRIVATE libabc)
abc_properties(abc PRIVATE)

option(ABC_USE_SLANG "Build the optional standalone SystemVerilog frontend" OFF)
if(ABC_USE_SLANG)
    if(WIN32)
        message(FATAL_ERROR
            "ABC_USE_SLANG is not supported on Windows. Build ABC normally; the Slang-independent SN package "
            "remains available for reading and processing .sn files.")
    endif()
    include(ExternalProject)
    set(SLANG_SOURCE_DIR "" CACHE PATH "Existing Slang checkout (optional)")
    set(SLANG_JOBS 1 CACHE STRING "Parallel jobs for the independent Slang build")
    set(SLANG_CXX_COMPILER "${CMAKE_CXX_COMPILER}" CACHE FILEPATH "C++20 compiler for sn")
    ExternalProject_Add(sn_companion
        SOURCE_DIR "${CMAKE_CURRENT_SOURCE_DIR}/tools/sn"
        BINARY_DIR "${CMAKE_CURRENT_BINARY_DIR}/sn-slang-build"
        CMAKE_ARGS
            -DCMAKE_BUILD_TYPE=Release
            -DCMAKE_CXX_COMPILER:FILEPATH=${SLANG_CXX_COMPILER}
            -DSLANG_SOURCE_DIR:PATH=${SLANG_SOURCE_DIR}
            -DCMAKE_RUNTIME_OUTPUT_DIRECTORY:PATH=${CMAKE_CURRENT_BINARY_DIR}/sn-slang-build/bin
            -DCMAKE_RUNTIME_OUTPUT_DIRECTORY_RELEASE:PATH=${CMAKE_CURRENT_BINARY_DIR}/sn-slang-build/bin
        BUILD_COMMAND ${CMAKE_COMMAND} --build <BINARY_DIR> --config Release
            --target sn --parallel ${SLANG_JOBS}
        INSTALL_COMMAND ${CMAKE_COMMAND} -E copy_if_different
            <BINARY_DIR>/bin/sn${CMAKE_EXECUTABLE_SUFFIX} $<TARGET_FILE_DIR:abc>
        BUILD_ALWAYS TRUE
        DEPENDS abc)
endif()

add_library(libabc-pic EXCLUDE_FROM_ALL ${ABC_SRC})
abc_properties(libabc-pic PUBLIC)
set_property(TARGET libabc-pic PROPERTY POSITION_INDEPENDENT_CODE ON)
set_property(TARGET libabc-pic PROPERTY OUTPUT_NAME abc-pic)

option(ABC_SKIP_TESTS "Skip configuring the optional test suite" OFF)
if(NOT ABC_SKIP_TESTS)
    enable_testing()
    include(FetchContent)
    FetchContent_Declare(
    googletest
    DOWNLOAD_EXTRACT_TIMESTAMP TRUE
    # Specify the commit you depend on and update it regularly.
    URL "https://github.com/google/googletest/archive/refs/tags/v1.14.0.zip"
    )
    FetchContent_MakeAvailable(googletest)
    include(GoogleTest)
    add_subdirectory(test)
endif()
