add_executable(aig_test aig_test.cc)

target_link_libraries(aig_test
    gtest_main
    libabc
)

gtest_discover_tests(aig_test
    WORKING_DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR}
)
