# compiles the three C files (macOS, clang)
cd "$(dirname "$0")"; mkdir -p operator/build check/build
clang -O3 -ffast-math -shared -fPIC -o operator/build/libgcon.dylib operator/gcon.c
clang -O3 -shared -fPIC -o operator/build/libsf2.dylib operator/ten/sf.c
clang -O3 -shared -fPIC -o check/build/libgr.dylib check/gr.c
