cmake_minimum_required(VERSION 3.28)

# Applies the Slang patch once; a source tree that already carries it is left alone.
find_program(git_exe git REQUIRED)
execute_process(COMMAND "${git_exe}" apply -p1 -R --check "${SLANG_PATCH}"
    WORKING_DIRECTORY "${SLANG_SOURCE_DIR}"
    RESULT_VARIABLE already_applied OUTPUT_QUIET ERROR_QUIET)
if(NOT already_applied EQUAL 0)
    execute_process(COMMAND "${git_exe}" apply -p1 "${SLANG_PATCH}"
        WORKING_DIRECTORY "${SLANG_SOURCE_DIR}" RESULT_VARIABLE result)
    if(NOT result EQUAL 0)
        message(FATAL_ERROR "Cannot apply ${SLANG_PATCH} to ${SLANG_SOURCE_DIR}")
    endif()
endif()
