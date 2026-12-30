"""Independent re-implementation for Erdos #883 (does not share code with v2/v3/v4.c).
Enumerates up-sets A (radical-divisibility order, ties by value) of size f(n)+1 top-down,
keeps those that are lex-canonical under big-prime swaps and locally Phi-maximal,
and finds a k-cycle in the coprime graph G(A) for each odd 3<=k<=n/3+1 by its own DFS."""
import sys, time
from math import gcd
def rad(m):
    r, d = 1, 2
    while d*d <= m:
        if m % d == 0:
            r *= d
            while m % d == 0: m //= d
        d += 1
    return r*(m if m > 1 else 1)
def isprime(p): return p > 1 and all(p % q for q in range(2, int(p**0.5)+1))
def nprimefactors(r): return sum(1 for q in range(2, r+1) if r % q == 0 and isprime(q))

def run(n, check_cycles=True):
    f = n//2 + n//3 - n//6; size = f+1; kmax = n//3 + 1
    R = {m: rad(m) for m in range(1, n+1)}
    W = {m: nprimefactors(R[m]) for m in range(1, n+1)}
    below = lambda w, v: w != v and R[v] % R[w] == 0 and (R[w] != R[v] or w < v)
    succ = {v: [u for u in range(1, n+1) if below(v, u)] for v in range(1, n+1)}
    nbr = {v: sum(1 << (u-1) for u in range(1, n+1) if u != v and gcd(u, v) == 1) for v in range(1, n+1)}
    big = {}
    for P in range(2, n+1):
        if isprime(P) and P*P > n: big.setdefault(n//P, []).append(P)
    bigof = {}
    for k, Ps in big.items():
        for P in Ps:
            for u in range(1, k+1): bigof[P*u] = P
    tier = {m: 0 if (isprime(m) and 6*m > n) else 1 for m in range(1, n+1)}
    g = {m: (m//bigof[m] if m in bigof else m) for m in range(1, n+1)}
    phi = {m: (tier[m], W[m], g[m]) for m in range(1, n+1)}
    assert sum(1 for m in range(2, n+1) if tier[m] == 1) + 1 > size
    # top-down order: reverse of (W, value) -> successors first
    order = sorted(range(1, n+1), key=lambda m: (W[m], m), reverse=True)
    full = (1 << n) - 1
    results = {'sets': 0}
    def canonical(Amask):
        for k, Ps in big.items():
            pats = []
            for P in Ps:
                # pattern in O over u ordered by (W(u)... ) same order as phi tie: (W[rad(P*u)], u)
                us = sorted(range(1, k+1), key=lambda u: (W[P*u], u))
                pats.append(tuple(0 if (Amask >> (P*u-1)) & 1 else 1 for u in us))
            if any(pats[i] < pats[i+1] for i in range(len(pats)-1)): return False
        return True
    def locally_max(Amask):
        Aset = [m for m in range(1, n+1) if (Amask >> (m-1)) & 1]
        Oset = [m for m in range(1, n+1) if not (Amask >> (m-1)) & 1]
        for w in Aset:
            for v in Oset:
                if phi[v] > phi[w] and (nbr[v] & Amask & ~(1 << (w-1)) & ~nbr[w]) == 0: return False
        return True
    import random
    class Budget(Exception): pass
    def search(Amask, k, verts, cand_order, budget):
        """Complete if budget is None: s runs over verts, later vertices only."""
        cnt = [0]
        excluded = 0
        for s in verts:
            allowed = Amask & ~excluded & ~(1 << (s-1))
            excluded |= 1 << (s-1)
            def dfs(cur, used, length):
                cnt[0] += 1
                if budget is not None and cnt[0] > budget: raise Budget()
                if length == k: return (nbr[cur] >> (s-1)) & 1
                cand = nbr[cur] & allowed & ~used
                if length == k-1: cand &= nbr[s]
                for b in cand_order(cand, used | (1 << (cur-1)), allowed):
                    if dfs(b, used | (1 << (b-1)), length+1): return True
                return False
            if dfs(s, 1 << (s-1), 1): return True
        return False
    def bits(c):
        out = []
        while c:
            b = c.bit_length(); out.append(b); c &= ~(1 << (b-1))
        return out
    def has_cycle(Amask, k):
        verts = [m for m in range(1, n+1) if (Amask >> (m-1)) & 1]
        deg = {m: bin(nbr[m] & Amask).count('1') for m in verts}
        vs = sorted(verts, key=lambda m: -deg[m])
        high_first = lambda c, used, allowed: bits(c)
        def warnsdorff(c, used, allowed):
            return sorted(bits(c), key=lambda b: bin(nbr[b] & allowed & ~used).count('1'))
        rng = random.Random(k*1000+n)
        def rnd(c, used, allowed):
            l = bits(c); rng.shuffle(l); return l
        for order_fn, budget in ((high_first, 20000), (warnsdorff, 20000), (rnd, 20000), (rnd, 200000)):
            try:
                return search(Amask, k, vs, order_fn, budget)
            except Budget:
                continue
        return search(Amask, k, vs, high_first, None)   # complete search, no budget
    fails = []
    def rec(i, Amask, cnt):
        if cnt == size:
            if canonical(Amask) and locally_max(Amask):
                results['sets'] += 1
                if check_cycles:
                    for k in range(3, kmax+1, 2):
                        if not has_cycle(Amask, k): fails.append((k, Amask))
            return
        if i == n or n - i < size - cnt: return
        v = order[i]
        # shortcut rules (consequences of local Phi-maximality, re-derived here):
        #  primes p > n/2 are never in A (swap with 1);
        #  a prime p with j=n//p>=2 can be in A only if the product of primes <= j is in A
        #  (when that product is <= n, and for j=2 only if tier(p)=0)
        can_in = True
        if isprime(v):
            j = n//v
            if j == 1: can_in = False
            else:
                pr = 1
                for q in range(2, j+1):
                    if isprime(q): pr *= q
                # pr is decided before v when pr is composite (more prime factors); pr=2 is decided after v
                if pr <= n and pr != v and j > 2 and not (Amask >> (pr-1)) & 1:
                    can_in = False
        can_out = True
        if v == 2:   # 2 not in A forbids tier-0 primes p with n//p == 2 in A
            if any((Amask >> (p-1)) & 1 for p in range(3, n+1) if isprime(p) and n//p == 2 and tier[p] == 0):
                can_out = False
        # v in A requires all successors in A
        if can_in and all((Amask >> (u-1)) & 1 for u in succ[v]):
            rec(i+1, Amask | (1 << (v-1)), cnt+1)
        if can_out: rec(i+1, Amask, cnt)
    sys.setrecursionlimit(100000)
    rec(0, 0, 0)
    return results['sets'], fails

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        t = time.time(); c, fl = run(n)
        print('n=%d sets=%d fails=%d time=%.1f' % (n, c, len(fl), time.time()-t), flush=True)
