# Use a pristine local copy per patch. FetchContent's disconnected update
# stamps do not track patch contents, and its checkout may have an older patch.
function(sn_patch_slang source result)
    find_package(Git REQUIRED)
    set(patch "${CMAKE_CURRENT_FUNCTION_LIST_DIR}/../patches/slang-sn-fixes.patch")
    set(probe "${CMAKE_CURRENT_FUNCTION_LIST_DIR}/patchSlangGitProbe.cmake")
    set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${patch}" "${probe}")
    file(SHA256 "${patch}" hash)
    file(SHA256 "${probe}" probe_hash)
    string(SHA256 hash "${sn_slang_pin}:${hash}:${probe_hash}")
    set(SLANG_SOURCE_DIR "${CMAKE_CURRENT_BINARY_DIR}/slang-${hash}")
    if(NOT EXISTS "${SLANG_SOURCE_DIR}/.sn-patched")
        # Only this private copy can be incomplete after an interrupted configure.
        file(REMOVE_RECURSE "${SLANG_SOURCE_DIR}")
        if(EXISTS "${source}/.git")
            execute_process(COMMAND "${GIT_EXECUTABLE}" clone --quiet --no-checkout
                "${source}" "${SLANG_SOURCE_DIR}" COMMAND_ERROR_IS_FATAL ANY)
            execute_process(COMMAND "${GIT_EXECUTABLE}" checkout --quiet --detach "${sn_slang_pin}"
                WORKING_DIRECTORY "${SLANG_SOURCE_DIR}" COMMAND_ERROR_IS_FATAL ANY)
        else()
            # A source archive (e.g. FETCHCONTENT_FULLY_DISCONNECTED): the revision cannot be checked.
            message(WARNING "${source} is not a Git checkout; applying the SN patch without checking ${sn_slang_pin}")
            file(COPY "${source}/" DESTINATION "${SLANG_SOURCE_DIR}")
            execute_process(COMMAND "${GIT_EXECUTABLE}" init --quiet
                WORKING_DIRECTORY "${SLANG_SOURCE_DIR}" COMMAND_ERROR_IS_FATAL ANY)
        endif()
        execute_process(COMMAND "${GIT_EXECUTABLE}" apply "${patch}"
            WORKING_DIRECTORY "${SLANG_SOURCE_DIR}" COMMAND_ERROR_IS_FATAL ANY)
        include("${probe}")
        file(TOUCH "${SLANG_SOURCE_DIR}/.sn-patched")
    endif()
    set(${result} "${SLANG_SOURCE_DIR}" PARENT_SCOPE)
endfunction()
