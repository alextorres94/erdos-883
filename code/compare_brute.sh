#!/bin/bash
# For 12<=n<=21 and odd lengths up to floor(n/3)+5, compare which lengths admit a bad set:
#   brute   = v883 in brute-force mode: all C(n, f(n)+1) sets;
#   v883    = v883 reduced: up-sets + Lemma 3 only;
#   verify  = verify883 (for n<=24 it runs without the Lemma 2 filter: up-sets + Lemma 3 + universal vertices out).
cd "$(dirname "$0")"
gcc -O2 -march=native -o verify883 verify883.c && gcc -O2 -march=native -o v883 v883.c
for n in 12 13 14 15 16 17 18 19 20 21; do kx=$(( n/3+5 ))
  b=$(./v883 $n 0 $kx 0 - 1 | tail -1); r=$(./v883 $n 0 $kx 1 - 0 | tail -1); v=$(./verify883 $n $kx 1 | tail -1)
  [ "$b" == "$r" ] && [ "$b" == "$v" ] && echo "n=$n all three agree  $b" || echo "n=$n DISAGREE brute[$b] v883[$r] verify883[$v]"
done
