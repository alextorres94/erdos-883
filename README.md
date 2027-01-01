# Erdős Problem #883: odd cycles in coprime graphs, verified for n ≤ 127

The question (Erdős–Sárközy): if $A\subseteq\{1,\dots,n\}$ and
$|A| > \lfloor n/2\rfloor+\lfloor n/3\rfloor-\lfloor n/6\rfloor$, must the coprime graph
of $A$ contain a cycle of every odd length $\ell \le n/3+1$?

**Result.** Yes, for every $n \le 127$. We checked this exhaustively, by computer, after a
proved reduction. Before this, the question had been checked only for $n \le 36$, by brute
force.

Three lemmas, proved in [WRITEUP.md](WRITEUP.md) §3, cut the search:

* an exchange lemma;
* a normal form for a potential-maximal counterexample;
* a big-prime symmetry.

Together they cut the $\binom{n}{f(n)+1}$ candidate sets down to a small family
$\mathcal F_n$. For example, at $n=36$ the family has 59 sets instead of $6\times10^8$, and
at $n=100$ it has $4.6\times10^5$ instead of $1.4\times10^{26}$. Every set in
$\mathcal F_n$ contains a cycle of every required length.

| file | content |
|---|---|
| `WRITEUP.md` | statement, proofs of the reduction, checks |
| `code/verify883.c` | main verifier, used for $25\le n\le127$ |
| `code/v883.c` | weaker reduction (Lemmas 1 and 3 only), used for $6\le n\le 24$; also a full brute-force mode |
| `code/indep.py`, `code/indep.c` | independent re-implementations (opposite enumeration order, own cycle search) |
| `code/spec_count.py` | counts $\mathcal F_n$ straight from its definition (WRITEUP §4), for comparing counts |
| `code/compare_brute.sh` | reduced searches against full brute force, $12\le n\le 21$ |
| `results/table.tsv` | per-$n$ family size, number of cycle searches, FAILS (always 0), time |
| `results/log_*.txt` | raw logs |

Build and run:

```bash
gcc -O2 -march=native -o code/verify883 code/verify883.c
```

```bash
./code/verify883 100
```

Author: Alex Torres. The computation and the write-up were done with Claude (Anthropic).

**Status.** VERIFIED by Erdős Problem a Day on 1 Jan 2027, row [3g3fpc](https://erdosproblemaday.com/submission/3g3fpc): part (i) of #883 holds for every n ≤ 127. The referees wrote two programs of their own from the three conditions in WRITEUP §4, without using our code. Their runs match `results/table.tsv` exactly for 25 ≤ n ≤ 127: the same |F_n|, the same number of cycle searches, and no failures. The statement for all n remains open.
