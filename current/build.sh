#!/usr/bin/env bash
# Build only the two single-layer ticket configurations. No datasets are opened.
set -euo pipefail
umask 077
cd -- "$(dirname -- "$0")"
out=${1:-bin}
mkdir -- "$out"
flags=(-std=c++20 -O3 -DNDEBUG -pthread -march=x86-64-v3)
inc=(-include sstream -Isrc/lab -Isrc/wide)
for src in CT util; do
    g++ "${flags[@]}" "${inc[@]}" -c "src/wide/$src.cpp" -o "$out/$src.o"
done
g++ "${flags[@]}" -c code/lifecycle_meter.cpp -o "$out/meter.o"

build_ticket() {
    mkdir -- "$out/$1"
    local exe="$out/$1/ticketbatch"
    shift
    g++ "${flags[@]}" "${inc[@]}" -DLC_DEEP "$@" -c code/cutbatch.cpp -o "$exe.o"
    g++ "${flags[@]}" "$exe.o" "$out/CT.o" "$out/util.o" -o "$exe"
    g++ "${flags[@]}" "$exe.o" "$out/CT.o" "$out/util.o" "$out/meter.o" -o "${exe}_mem"
}
build_ticket 512-384
build_ticket 4096-256 -DTICKET_SPARSE
sha256sum "$out"/{512-384,4096-256}/ticketbatch{,_mem}
