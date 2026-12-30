#!/bin/bash
# Usage: code/run_range.sh FIRST LAST   -> one line per n on stdout (verify883 output + wall time)
cd "$(dirname "$0")"
[ -x verify883 ] || gcc -O2 -march=native -o verify883 verify883.c
for n in $(seq "$1" "$2"); do s=$(date +%s.%N); r=$(./verify883 $n | tr '\n' ' '); echo "$r time=$(echo "$(date +%s.%N)-$s" | bc)"; done
