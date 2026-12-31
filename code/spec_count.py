"""Count F_n directly from its definition in WRITEUP.md §4 (conditions 1-3), with no shortcuts.

Enumerates every down-set O of size n-f(n)-1 for the order w < v (rad(w) | rad(v), ties by
value), sets A = [n] - O, and keeps A if it is locally maximal (condition 2) and canonical
(condition 3). Compare the printed counts with results/table.tsv. Pure Python; fine up to n ~ 54.
Usage: python3 code/spec_count.py 25 26 ... 54
"""
import sys
from math import gcd

def isprime(p):
    return p > 1 and all(p % q for q in range(2, int(p ** 0.5) + 1))

def rad(m):
    r = 1
    for q in range(2, m + 1):
        if m % q == 0 and isprime(q): r *= q
    return r

def count(n):
    f = n // 2 + n // 3 - n // 6
    R = {m: rad(m) for m in range(1, n + 1)}
    om = {m: sum(1 for q in range(2, m + 1) if R[m] % q == 0 and isprime(q)) for m in range(1, n + 1)}
    below = {v: [w for w in range(1, n + 1) if w != v and R[v] % R[w] == 0 and (R[w] != R[v] or w < v)]
             for v in range(1, n + 1)}
    N = {v: {u for u in range(1, n + 1) if u != v and gcd(u, v) == 1} for v in range(1, n + 1)}
    big = {}
    for P in range(2, n + 1):
        if isprime(P) and P * P > n:
            big.setdefault(n // P, []).append(P)
    g = {}
    for m in range(1, n + 1):
        g[m] = m
        for k, Ps in big.items():
            for P in Ps:
                if m % P == 0: g[m] = m // P
    tier = {m: 0 if (isprime(m) and 6 * m > n) else 1 for m in range(1, n + 1)}
    phi = {m: (tier[m], om[m], g[m]) for m in range(1, n + 1)}
    order = sorted(range(1, n + 1), key=lambda m: (om[m], m))   # a linear extension of <
    target = n - f - 1
    total = 0

    def ok(O):
        A = set(range(1, n + 1)) - O
        for k, Ps in big.items():                       # condition 3
            pos = sorted(range(1, k + 1), key=lambda u: (om[u], u))
            words = [tuple(1 if P * u in O else 0 for u in pos) for P in sorted(Ps)]
            if any(words[i] < words[i + 1] for i in range(len(words) - 1)): return False
        for w in A:                                       # condition 2
            for v in O:
                if phi[v] > phi[w] and (N[v] & A) - {w} <= N[w]: return False
        return True

    def rec(i, O):
        nonlocal total
        if len(O) == target:
            total += ok(O); return
        if i == n or n - i < target - len(O): return
        v = order[i]
        if all(w in O for w in below[v]):                 # condition 1 (O is a down-set)
            O.add(v); rec(i + 1, O); O.discard(v)
        rec(i + 1, O)
    rec(0, set())
    return total

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        print('n=%d |F_n|=%d' % (n, count(n)), flush=True)
