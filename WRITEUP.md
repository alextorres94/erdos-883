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

This extends the verified range from $n\le36$ to $n\le127$. The whole run takes a few CPU
hours, most of it at $n\ge115$. A mathematical reduction, proved in §3, replaces the
$\binom{n}{f(n)+1}$ sets with a much smaller family $\mathcal F_n$. At $n=36$ that family
has 59 sets instead of $6.0\times10^8$, and at $n=48$ it has 169 sets instead of
$1.1\times10^{12}$. At $n=100$ it has $4.6\times10^5$ sets, against
$\binom{100}{68}\approx 2.6\times10^{26}$.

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
$N(v)\subseteq N(w)$. We use the order $w\prec v$, meaning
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

For 2: if $w\prec v$, then $N(v)\subseteq N(w)$. If $v$ is prime, then $w=1$, which 1
excludes. Otherwise $v$ is tier 1. If $\mathrm{rad}(w)\ne\mathrm{rad}(v)$, then
$\omega(w)<\omega(v)$. If the radicals are equal, both elements lie in the same block or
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
* an early form of local maximality, tested against the superset $[n]\setminus O$ of the
  final $A$, which is valid because the condition is monotone.

At each leaf it applies the full local-maximality test. For every surviving $A$ and every
odd $\ell\in[3,\lfloor n/3\rfloor+1]$, it runs an exhaustive depth-first search for an
$\ell$-cycle. The search is complete: each start vertex excludes the earlier ones. In the
whole range the search **always found the cycle** (FAILS=0).

Table 1 gives $|\mathcal F_n|$ for selected $n$; `results/` has every $n$.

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

## Reproduction

```
gcc -O2 -march=native -o verify883 code/verify883.c
./verify883 100          # prints |F_n|, the number of cycle searches and FAILS
python3 code/indep.py 25 26 ... 66
```

[ErSa97] P. Erdős, G. N. Sárközy, *On cycles in the coprime graph of integers*,
Electron. J. Combin. 4(2) (1997), R8.
