# Erdős Problem #883: exhaustive verification for every n ≤ 127

**Author:** Alex Torres (computation and write-up assisted by Claude, Anthropic)

## 1. The question

For $A\subseteq\{1,\dots,n\}$ let $G(A)$ be the coprime graph on $A$: two distinct
integers are adjacent when they are coprime. Put

$$f(n)=\lfloor n/2\rfloor+\lfloor n/3\rfloor-\lfloor n/6\rfloor ,$$

the number of integers in $[n]$ divisible by 2 or 3. Erdős and Sárközy [ErSa97] asked
whether every $A\subseteq[n]$ with $|A|>f(n)$ has, in $G(A)$, a cycle of every odd
length $\ell$ with $3\le\ell\le n/3+1$. This is part (i) of `erdos_883` in Formal
Conjectures, where $n/3$ is the integer quotient $\lfloor n/3\rfloor$.

The bound $f(n)$ would be sharp. The set $B_n$ of integers divisible by 2 or 3 splits into
the even numbers and the odd multiples of 3. Each class is independent in $G$, so
$G(B_n)$ is bipartite and has no odd cycle.

**What was known.** Erdős and Sárközy proved the statement for $\ell\le cn$ with a small
constant $c>0$. The working report of erdosproblemaday.com (27 July 2026) checked
$6\le n\le 36$ by brute force over all $\binom{n}{f(n)+1}$ sets: $1.38\times10^9$ sets in
total, and $6\times10^8$ at $n=36$ alone. The report estimates $n=48$ at about 54
core-hours with that method.

## 2. Result

> **Theorem (computer-assisted).** For every $n$ with $6\le n\le 127$, every
> $A\subseteq[n]$ with $|A|>f(n)$, and every odd $\ell$ with
> $3\le\ell\le\lfloor n/3\rfloor+1$, the graph $G(A)$ contains a cycle of length
> $\ell$.

This extends the verified range from $n\le36$ to $n\le127$. The whole run takes about 4.5
CPU hours, nine tenths of it at $n\ge120$. A mathematical reduction, proved in §3, replaces the
$\binom{n}{f(n)+1}$ sets with a much smaller family $\mathcal F_n$. At $n=36$ that family
has 59 sets instead of $6.0\times10^8$, and at $n=48$ it has 169 sets instead of
$1.1\times10^{12}$. At $n=100$ it has $4.6\times10^5$ sets, against
$\binom{100}{68}\approx 1.4\times10^{26}$. The largest family is $|\mathcal F_n|=27{,}455{,}656$,
for $n=125,126,127$.

## 3. The reduction

Fix $n$ and an odd $\ell$. Write $N(v)=\{u\in[n]:u\ne v,\ \gcd(u,v)=1\}$. Since
$|A|>f(n)$ is monotone, it suffices to treat $|A|=f(n)+1$. Call $A$ *bad* if
$|A|=f(n)+1$ and $G(A)$ has no $C_\ell$.

**Lemma 1 (exchange).** Let $A$ be bad, $w\in A$, $v\notin A$, with
$N(v)\cap(A\setminus\{w\})\subseteq N(w)$. Then $A'=(A\setminus\{w\})\cup\{v\}$ is bad.

*Proof.* Let $Z$ be an $\ell$-cycle in $G(A')$. If $v\notin Z$, then $Z\subseteq A$,
which is impossible. Otherwise the two neighbours of $v$ on $Z$ lie in
$A\setminus\{w\}$, so they lie in $N(w)$. Also $w\notin Z$, because $w\notin A'$.
Replacing $v$ by $w$ therefore gives an $\ell$-cycle in $G(A)$. $\square$

The hypothesis holds in particular when $\mathrm{rad}(w)\mid\mathrm{rad}(v)$, because then
$N(v)\setminus\{w\}\subseteq N(w)$. Removing $w$ matters only for $w=1$, since $1\in N(v)$ but
$1\notin N(1)$. For $w>1$, $w$ shares a prime with $v$, so $w\notin N(v)$. We use the order $w\prec v$, meaning
$\mathrm{rad}(w)\mid\mathrm{rad}(v)$ and either $\mathrm{rad}(w)\ne\mathrm{rad}(v)$ or $w<v$.

**Potential.** Call a prime $p$ *tier 0* if $p>n/6$, and call every other integer,
including 1, *tier 1*. A prime $P>\sqrt n$ is a *block prime*. For $a=Pu$ with $P$ a block
prime, set $g(a)=u$; otherwise set $g(a)=a$. Let $\omega$ count distinct prime factors,
and with $M=n+1$ define

$$\varphi(a)=\mathrm{tier}(a)M^2+\omega(a)M+g(a),\qquad \Phi(A)=\sum_{a\in A}\varphi(a).$$

Comparing two values of $\varphi$ is the lexicographic comparison of
$(\mathrm{tier},\omega,g)$.

**Lemma 2 (normal form).** Let $n\ge25$; for these $n$ the number of tier-1 integers in
$[2,n]$ is at least $f(n)+1$. Suppose a bad set exists, and let $A^*$ maximise $\Phi$
among bad sets. Then:

1. $1\notin A^*$;
2. $A^*$ is an up-set for $\prec$: if $w\in A^*$ and $w\prec v$, then $v\in A^*$;
3. *local maximality*: no $w\in A^*$, $v\notin A^*$ satisfy both
   $N(v)\cap(A^*\setminus\{w\})\subseteq N(w)$ and $\varphi(v)>\varphi(w)$.

Consequences of 3 (each is an instance of it):

* $A^*$ contains no prime $p>n/2$. Exchange $p$ for 1, using $N(1)=[n]\setminus\{1\}$
  and $\varphi(1)>\varphi(p)$.
* Let $p$ be a prime with $j=\lfloor n/p\rfloor\ge2$, let $\Pi_j=\prod_{q\le j}q\le n$ with
  $\Pi_j\ne p$, and require $j\ge3$ or $\mathrm{tier}(p)=0$. If $p\in A^*$, then
  $\Pi_j\in A^*$. By 2, every multiple $ip$ is in $A^*$, and $\Pi_j$ shares a prime with
  every $i\le j$. So $p$ can be exchanged for $\Pi_j$, and $\varphi(\Pi_j)>\varphi(p)$.

*Proof.* Property 3 holds because by Lemma 1 the exchange would give a bad set of larger
$\Phi$.

For 1: if $1\in A^*$, then 3 applied with $w=1$ puts every $v$ with
$\varphi(v)>\varphi(1)$ into $A^*$. That is every tier-1 integer in $[2,n]$, so
$|A^*|>f(n)+1$, a contradiction.

For 2: if $w\prec v$, then $N(v)\setminus\{w\}\subseteq N(w)$, so the hypothesis of
Lemma 1 holds. If $v$ is prime, then $w=1$, which 1 excludes. Otherwise $v$ is tier 1. If
$w$ is tier 0, then $\varphi(v)>\varphi(w)$ already by tier. Otherwise both are tier 1. If
$\mathrm{rad}(w)\ne\mathrm{rad}(v)$, then $\omega(w)<\omega(v)$. If the radicals are equal, both elements lie in the same block or
both lie outside the blocks, so $g(w)<g(v)$. In every case $\varphi(v)>\varphi(w)$, and 3
applies. $\square$

**Lemma 3 (symmetry).** Let $P\ne Q$ be block primes with
$\lfloor n/P\rfloor=\lfloor n/Q\rfloor$. Exchanging the exponents of $P$ and $Q$ is a
bijection $\sigma$ of $[n]$ that preserves coprimality and $\Phi$. Hence the
$\Phi$-maximisers are permuted among themselves. Within each class of such primes, the
patterns $\{u: Pu\notin A\}$ can therefore be taken in non-increasing lexicographic order.

*Proof.* Since $P^2,Q^2,PQ>n$, every element of $[n]$ has the form $r$, $Pu$ or $Qu$ with
$u\le\lfloor n/P\rfloor$, and $\sigma$ maps $Pu\leftrightarrow Qu$. Tier, $\omega$ and $g$
are invariant. In particular $P>n/6$ if and only if $\lfloor n/P\rfloor\le5$, if and only
if $Q>n/6$. $\square$

**Corollary.** For $n\ge25$, if a bad set exists for some $\ell$, then one exists in the
family $\mathcal F_n$. $\mathcal F_n$ consists of the up-sets $A$ of size $f(n)+1$ that
avoid 1 and every prime $>n/2$, are lexicographically canonical in the sense of Lemma 3,
and are locally maximal in the sense of Lemma 2(3). The family $\mathcal F_n$ does not
depend on $\ell$.

For $6\le n\le24$ the hypothesis of Lemma 2 fails. There we use Lemma 1 alone:
up-sets in $\prec$ plus Lemma 3, with potential $(\omega,g)$. These $n$ are also covered by
the site's brute force.

## 4. Computation

`code/verify883.c` enumerates the complements $O=[n]\setminus A$. These are down-sets of
size $n-f(n)-1$, built in a linear extension of $\prec$. The enumeration enforces:

* the down-set property;
* the canonical order of Lemma 3, incrementally;
* the implications of Lemma 2;
* an early form of local maximality, tested against $[n]\setminus O$ for the current
  partial $O$, a superset of the final $A$. This is valid because the condition is
  monotone.

At each leaf it applies the full local-maximality test. For every surviving $A$ and every
odd $\ell\in[3,\lfloor n/3\rfloor+1]$, it runs an exhaustive depth-first search for an
$\ell$-cycle. The search is complete: each start vertex excludes the earlier ones. In the
whole range the search **always found the cycle** (FAILS=0).

**Exact definition of $\mathcal F_n$, for comparing counts.** Lemma 3 allows any fixed
lexicographic convention, and $|\mathcal F_n|$ depends on which one is chosen; the FAILS
result does not. The convention used for every count reported here (Table 1,
`results/table.tsv`) is the following. For $n\ge25$, $\mathcal F_n$ is the set of
$A\subseteq[n]$ with $|A|=f(n)+1$ such that:

1. $A$ is an up-set for $\prec$: if $w\in A$, $\mathrm{rad}(w)\mid\mathrm{rad}(v)$, and
   either $\mathrm{rad}(w)\ne\mathrm{rad}(v)$ or $w<v$, then $v\in A$;
2. there are no $w\in A$ and $v\notin A$ with $\varphi(v)>\varphi(w)$ and
   $N(v)\cap(A\setminus\{w\})\subseteq N(w)$. Here $\varphi$ is compared
   lexicographically as $(\mathrm{tier},\omega(\mathrm{rad}\,a),g(a))$, as in §3;
3. it satisfies the canonical order below.

For condition 3, group the primes $P>\sqrt n$ by $k=\lfloor n/P\rfloor$; this includes the
primes $>n/2$, with $k=1$. Let $P_1<\dots<P_m$ be one group. Give each $P_i$ the 0/1 word
$b_i=(b_i(u))_u$ with $b_i(u)=1$ if and only if $P_iu\notin A$. The positions
$u=1,\dots,k$ are ordered by $(\omega(u),u)$ increasing, and the first position is the most
significant. Condition 3 requires $b_1\ge b_2\ge\dots\ge b_m$ lexicographically, in every
group.

Conditions 1–3 are all that is needed. The other properties used to prune the search
follow from 1 and 2: $1\notin A$, no prime $>n/2$ in $A$, and the prime rule. With a
different convention for condition 3, for example another order of the positions $u$ or of
the primes, $|\mathcal F_n|$ changes. For $n\le24$, the counts in `results/table.tsv` are
those of `v883.c`: up-sets for $\prec$ that are canonical in its own sense (the
pattern of $P$ read as a binary number with bit $u-1$ for position $u$, non-increasing in
$P$). That family has no local-maximality condition.

`code/spec_count.py` counts $\mathcal F_n$ straight from conditions 1–3, with no pruning. For
$n=25,\dots,36,40,44,48$ it gives exactly the counts in `results/table.tsv`.

Table 1 gives $|\mathcal F_n|$ for selected $n$; `results/table.tsv` has every $n$.
The times are wall-clock seconds, with three or four runs sharing a 4-core machine.

**Table 1.**

| n | f(n) | odd ℓ up to | sets of size f(n)+1 | \|F_n\| | cycle searches | seconds |
|---|---|---|---|---|---|---|
| 36 | 24 | 13 | 6.0·10^8 | 59 | 354 | 0.0 |
| 48 | 32 | 17 | 1.1·10^12 | 169 | 1,352 | 0.0 |
| 60 | 40 | 21 | 2.0·10^15 | 1,360 | 13,600 | 0.0 |
| 72 | 48 | 25 | 3.9·10^18 | 6,037 | 72,444 | 0.2 |
| 84 | 56 | 29 | 7.5·10^21 | 13,683 | 191,562 | 0.3 |
| 96 | 64 | 33 | 1.5·10^25 | 373,148 | 5,970,368 | 13.4 |
| 100 | 67 | 33 | 1.4·10^26 | 457,843 | 7,325,488 | 14.4 |
| 110 | 73 | 37 | 1.3·10^29 | 923,802 | 16,628,436 | 42.2 |
| 115 | 76 | 39 | 3.9·10^30 | 1,389,645 | 26,403,255 | 63.9 |
| 120 | 80 | 41 | 5.7·10^31 | 11,271,377 | 225,427,540 | 703.2 |
| 123 | 82 | 41 | 3.8·10^32 | 21,733,836 | 434,676,720 | 1853.8 |
| 124 | 83 | 41 | 5.6·10^32 | 26,119,018 | 522,380,360 | 2801.2 |
| 125 | 83 | 41 | 1.7·10^33 | 27,455,656 | 549,113,120 | 2917.7 |
| 126 | 84 | 43 | 2.5·10^33 | 27,455,656 | 576,568,776 | 2587.9 |
| 127 | 84 | 43 | 7.6·10^33 | 27,455,656 | 576,568,776 | 1889.9 |


## 5. Checks

1. **Agreement with full brute force where bad sets exist.** For $12\le n\le21$ we took
   odd $\ell$ up to $\lfloor n/3\rfloor+5$, which includes lengths above the conjectured
   range where bad sets do exist. Three runs were compared (`code/compare_brute.sh`,
   `results/compare_brute.txt`):
   * full brute force over all $\binom{n}{f(n)+1}$ sets;
   * the reduction of Lemmas 1 and 3 (`v883`);
   * `verify883`.

   All three report exactly the same lengths $\ell$ for which a bad set exists, so
   neither reduction loses a bad set.

   For $n\le24$, `verify883` runs without the Lemma 2 filter. It still forces the
   *universal* vertices out of $A$: these are 1 and the primes $>n/2$, which are coprime to
   every other element. Lemma 1 lets a universal vertex of $A$ be exchanged for any
   element outside $A$. Whenever $n-f(n)-1$ is at least the number of universal vertices,
   which the program checks, a bad set therefore exists with no universal vertex. The
   up-set argument then runs with the potential $(\omega,g)$.
2. **Independent implementations.** `code/indep.py` and its C translation `code/indep.c`
   share no code with `verify883.c`, and they search in the opposite direction:
   * they build $A$ top-down, from the largest $(\omega,\text{value})$;
   * they test canonicity and local maximality from scratch on each final set;
   * their cycle search uses a different order of start vertices and neighbours.

   For every $25\le n\le66$ (Python) and every $25\le n\le72$ (C) they give exactly the
   same $|\mathcal F_n|$ as `verify883`, and they find every cycle.
3. **Weaker reduction.** `code/v883.c` uses only up-sets and Lemma 3, so its family is
   much larger: $1.3\times10^6$ canonical sets at $n=70$. It covers every $6\le n\le70$,
   and it too finds every cycle in every case.

**What did not shrink the family further.** We tried exchanges of two elements at once:
$A\to A-\{w_1,w_2\}+\{v_1,v_2\}$, valid when $G(A-\{w_1,w_2\}+\{v_1,v_2\})$ embeds in $G(A)$
with the rest fixed, and improving when $\Phi$ increases. For $n=48,60,72$ not a single
member of $\mathcal F_n$ admits such an exchange, so $\mathcal F_n$ is already rigid at
that level.
## 6. What remains

The theorem is a finite verification. The uniform statement for all $n$ remains open.
The obstacle described in the site's report, a Hall-type expansion near
$\ell\approx n/3$, is untouched. Lemmas 1–3, however, are uniform in $n$. They show that a
counterexample, if one exists, can be taken to be an up-set in the radical order that is
locally maximal for exchanges. That is a strong structural restriction, and it may help a
proof.

Claims of a proof for all $n$ already exist: Della Pietra (July 2026); Jentges, Zenodo,
doi:10.5281/zenodo.23482077; and the Lean proof linked in Formal Conjectures pull request #9158.
None of them has been refereed. The finite check here is independent of all three: for
$n\le127$ it confirms the statement without relying on any of them.

*Revision, 31 Dec 2026 (after the review of row 3g3fpc).* §3: $N(v)\subseteq N(w)$ is now
stated as $N(v)\setminus\{w\}\subseteq N(w)$, which is needed for $w=1$; the up-set proof
now treats a tier-0 $w$ explicitly. §6: added the paragraph on the existing all-$n$ claims.
No result or count changed.

## Reproduction

```
gcc -O2 -march=native -o code/verify883 code/verify883.c
code/verify883 100                  # prints |F_n|, the number of cycle searches and FAILS
code/run_range.sh 25 127            # one log line per n (results/log_verify883_*.txt)
code/compare_brute.sh               # results/compare_brute.txt
python3 code/indep.py 25 26 27      # ... up to 66; results/log_indep_py.txt
gcc -O2 -o code/indepc code/indep.c && code/indepc 72   # results/log_indep_c.txt
python3 code/make_table.py          # rebuilds results/table.tsv from the logs
```

[ErSa97] P. Erdős, G. N. Sárközy, *On cycles in the coprime graph of integers*,
Electron. J. Combin. 4(2) (1997), R8.
