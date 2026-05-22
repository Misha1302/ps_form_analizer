cmake_minimum_required(VERSION 4.0)

project(ps_form_analyzer C)

set(CMAKE_C_STANDARD 17)
set(CMAKE_C_STANDARD_REQUIRED ON)
set(CMAKE_C_EXTENSIONS OFF)

add_executable(LLVM main.c)

option(ENABLE_SANITIZERS "Enable sanitizers in Debug builds" ON)
option(ENABLE_NATIVE_OPTIMIZATIONS "Enable -march=native in Release builds" ON)
option(ENABLE_LTO "Enable LTO/IPO in Release builds" ON)

# Debug-only define.
target_compile_definitions(LLVM PRIVATE CLION_DEBUG)

if (CMAKE_C_COMPILER_ID MATCHES "Clang|GNU")

    # Debug: удобная отладка + sanitizers.
    if (ENABLE_SANITIZERS)
        target_compile_options(LLVM PRIVATE
                $<$<CONFIG:Debug>:
                -g
                -Og
                -fno-omit-frame-pointer
                -fsanitize=address,undefined
                >
        )

        target_link_options(LLVM PRIVATE
                $<$<CONFIG:Debug>:
                -fsanitize=address,undefined
                >
        )
    else ()
        target_compile_options(LLVM PRIVATE
                $<$<CONFIG:Debug>:
                -g
                -O0
                -fno-omit-frame-pointer
                >
        )
    endif ()

    # Release: скорость.
    target_compile_options(LLVM PRIVATE
            $<$<CONFIG:Release>:
            -O3
            -DNDEBUG
            >
    )

    if (ENABLE_NATIVE_OPTIMIZATIONS)
        target_compile_options(LLVM PRIVATE
                $<$<CONFIG:Release>:
                -march=native
                >
        )
    endif ()

endif ()

# LTO / IPO только для Release.
if (ENABLE_LTO)
    include(CheckIPOSupported)
    check_ipo_supported(RESULT ipo_supported OUTPUT ipo_error)

    if (ipo_supported)
        set_property(TARGET LLVM PROPERTY INTERPROCEDURAL_OPTIMIZATION_RELEASE TRUE)
    endif ()
endif ()