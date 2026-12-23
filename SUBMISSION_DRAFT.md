# Erdős Problem #32: exact minimal finite additive complements of the primes

verdict: ready_to_submit

**Public name:** Txena  
**Problem:** [Erdős #32](https://www.erdosproblems.com/32)  
**Claim type:** finite computational partial result; not a solution and not an asymptotic bound.

## Summary
Let $f(N)$ be the least size of a set $A\subset\mathbb Z_{\ge0}$ such that every integer $2\le n\le N$ is $p+a$ with $p$ prime and $a\in A$.
We determine $f(N)$ exactly for every $2\le N\le1210$. The largest $N$ with $f(N)\le k$ is given for each $k\le15$, with a witness and an
exhaustive computer proof that $N+1$ is impossible.

## Status of the problem
Problem #32 is asymptotic: is there an $A$ with $A+P$ containing all large integers and $|A\cap[1,N]|=o((\log N)^2)$, or even $O(\log N)$?
This result does not bear on either question. The preprint [arXiv:2610.14127](https://arxiv.org/abs/2610.14127) (A. Radomskii, v3, 1 Nov 2026) states
$B(X)\gg\log X\log\log X$ for every such complement, a negative answer to the $O(\log N)$ question. The
[formal-conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/32.lean) lists that
question as solved and the $o((\log N)^2)$ question as open. We have not checked the preprint's proof, and nothing here depends on it.

## Definition
f(N) = min |A| over sets A ⊂ {0,1,2,...} such that every integer n with 2 ≤ n ≤ N is n = p + a, p prime, a ∈ A.
M(k) = max{N : f(N) ≤ k}. As f is nondecreasing, f(N) = k exactly when M(k-1) < N ≤ M(k).
(With A ⊂ {1,2,...} and range 3 ≤ n ≤ N, A -> A+1 is a bijection, so thresholds become M(k)+1.)

These conventions are ours: the brief says "exact minimal additive complements beyond N=128" without
defining the finite problem, and no source for the N=128 baseline was found.

## Result
| k | M(k) | witness A |
|---|---|---|
| 1 | 3 | 0 |
| 2 | 8 | 0, 1 |
| 3 | 14 | 0, 1, 7 |
| 4 | 26 | 0, 2, 3, 5 |
| 5 | 39 | 0, 1, 2, 5, 24 |
| 6 | 94 | 0, 2, 3, 4, 5, 7 |
| 7 | 118 | 0, 2, 3, 4, 5, 7, 93 |
| 8 | 149 | 0, 2, 3, 7, 18, 25, 34, 35 |
| 9 | 179 | 0, 2, 3, 10, 15, 18, 19, 35, 82 |
| 10 | 302 | 0, 1, 4, 5, 8, 9, 72, 73, 86, 87 |
| 11 | 395 | 0, 1, 2, 4, 5, 9, 58, 73, 77, 104, 216 |
| 12 | 534 | 0, 1, 2, 5, 6, 8, 9, 55, 59, 63, 64, 166 |
| 13 | 591 | 0, 1, 3, 4, 7, 11, 22, 32, 75, 96, 104, 107, 370 |
| 14 | 802 | 0, 1, 7, 8, 9, 26, 32, 36, 41, 59, 95, 108, 243, 310 |
| 15 | 958 | 0, 1, 2, 8, 9, 10, 16, 17, 63, 79, 174, 175, 333, 341, 532 |

So f(N) is known exactly for every 2 ≤ N ≤ 958; e.g. f(128)=8, f(256)=10, f(512)=12, f(802)=14, f(803)=f(958)=15.
A 16-element witness covers [2,1210], and f(959) ≥ 16, so **f(N)=16 for 959 ≤ N ≤ 1210**. Together, f(N) is determined for all
2 ≤ N ≤ 1210. Whether M(16)=1210 is not claimed: 1210 is only the reach of the witness below.

A16 = {0,2,3,4,5,6,7,76,78,79,111,133,194,196,219,221}

The lower bound for k = 15 (no 15 shifts cover [2,959]) takes about 20 CPU minutes and is **not** rechecked by the default
`verify.py` run, only by `verify.py --deep`. The claims for N ≤ 802, and the witnesses for 958 and 1210, are in the default run.

## Proof method
*Upper bounds:* direct check of each witness.

*Lower bounds:* exhaustive branching. Choose an uncovered n; some a with n-a prime must be in A; try each,
excluding shifts already tried at earlier siblings. Prune with the following lemma.

**Lemma.** Let U be the uncovered set and r the number of shifts left. An even a covers odd n only through odd
primes, and covers at most one even n (n=a+2). An odd a covers even n only through odd primes, and at most one
odd n (n=a+2). Hence, if j of the remaining shifts are even, and T_q(j) is the sum of the j largest
|(a+P)∩U| over available a of parity q (0 even, 1 odd), then
|U_odd| ≤ T_0(j)+(r-j), |U_even| ≤ T_1(r-j)+j, |U| ≤ T_0(j)+T_1(r-j).
If no j in 0..r satisfies all three, the state is infeasible.
*Proof.* n=p+a with n≡a mod 2 forces p=2; sum the individual coverage counts over the r shifts. ∎

*Shift exclusion (used by `verify_lb.cpp`).* The lemma is also applied to each possible next shift a, i.e. to
(U minus (a+P), r-1), with the gains at U as upper bounds (gains only shrink as U shrinks). If it fails, a is in no
solution of the current state and is excluded from that subtree.

**Mod-6 lemma (used by `verify_lb6.cpp`).** Primes p ≥ 5 are ±1 mod 6. So a shift a ≡ c (mod 6) covers, through p ≥ 5, only
n ≡ c+1 or c-1, and otherwise only n = a+2 (class c+2) and n = a+3 (class c+3). Write U_t for the uncovered n ≡ t (mod 6).
For an available a in class c let g1(a), g2(a) be the numbers of n in U_{c+1}, U_{c-1} with n-a a prime ≥ 5, and let
s(a) = g1(a)+g2(a)+[a+3 ∈ U]. Let K1_c(j), K2_c(j), S_c(j) be the sums of the j largest values of g1, g2, s in class c.
If r shifts, n_c of them in class c, cover U, then
(i) |U_t| ≤ K1_{t-1}(n_{t-1}) + K2_{t+1}(n_{t+1}) + n_{t-2} + n_{t-3} for every t mod 6;
(ii) for q = 0,1, the uncovered n of parity 1-q number at most Σ_{c≡q (2)} S_c(n_c) + Σ_{c≡1-q (2)} n_c.
If no (n_0,...,n_5) with sum r satisfies (i) and (ii), the state is infeasible.
*Proof.* In (i), class t is reached through p ≥ 5 only from classes t-1 (counted by g1) and t+1 (counted by g2), and each shift of
class t-2 (p=2) or t-3 (p=3) adds at most one n. In (ii), a shift of parity q reaches parity 1-q exactly through odd p,
which s counts, and a shift of parity 1-q reaches it only through p=2, at most one n. Sum over the shifts. ∎
*Exclusion.* If a solution contains a, of class c, the same inequalities hold with one of the n_c top terms of class c replaced by a's
own g1, g2, s. If that fails for every (n_c) with n_c ≥ 1, a is in no solution of this state and is excluded from its subtree.
The six-class form is applied when r ≤ 8 shifts are left; above that, only (ii) with the parity counts.
Solutions with fewer than r shifts are included, since all the bounds are monotone in the counts.

**Weight bound (used by `verify_w.cpp`, a separate checker).** Let w_n ≥ 0 be any weights on U, and w(X) the sum over X. If r shifts cover U, then the r
largest values of w((a+P)∩U) over live a sum to at least w(U). If a given a is one of those shifts, then w((a+P)∩U) plus the r-1 largest values is at
least w(U). *Proof.* The covering sets have union U and w ≥ 0. ∎ This holds for every w, so the heuristic choosing w (integer weights 0..255
depending on n mod 30, adjusted towards under-covered classes) cannot affect correctness, only speed.

## Verification
- `python3 verify.py` (Python ≥3.10 and a C++17 compiler) rechecks every witness and redoes the exhaustions for k ≤ 14: k ≤ 11 in
  pure Python, k = 12, 13, 14 in `verify_lb.cpp`, compiled fresh. Exit 0 means all of these passed. It names the k = 15
  exhaustion as not rechecked.
- `python3 verify.py --deep` does all of that plus the k = 15 exhaustion (`verify_lb6.cpp`). `--deep --only 15` runs the
  k = 15 exhaustion alone and ends with exit 2 ("PARTIAL run only") when it passes, since the other k are skipped.

- `python3 planted_test.py` and `python3 audit_r6.py 9` are the audit tests described below (about 30 s each on a busy machine).
- `prune_test*.py`, `controls*.py` need the checkers built first: `for x in verify_lb verify_lb6 verify_w; do c++ -O3 -march=native -std=c++17 -pthread $x.cpp -o $x; done`.
  `crosscheck.py` needs `cadical`.

What the checks do and do not establish:
- k ≤ 4: also literal brute force. k ≤ 8: also SAT (cadical), both sides of each threshold (`crosscheck.py`). Neither uses the lemma.
- `audit_r6.py`, written from the definition alone and importing nothing from `verify.py`: every witness covers [2,M] and misses M+1; for k ≤ 9 it
  redoes both sides of each threshold by a search using only |U| ≤ sum of the r largest gains.
- `planted_test.py`: tests the pruning code of `verify_lb.cpp` and `verify_lb6.cpp` at full size. It builds states with a known solution (all partial
  choices from the witnesses for k = 12..15, plus random ones). 85,382 states per checker: none was pruned and no needed shift was excluded.
  Three deliberately broken versions were all caught. This is strong evidence for the code, not a proof of it.
- `prune_test.py`: `verify_lb` agrees with an unpruned search for every k ≤ 5 and 2 ≤ N ≤ M(k)+6 (115 cases).
- `controls.py`: `verify_lb` gives the right answer at both M(k) and M(k)+1 for k ≤ 12.
- `controls6.py`, `prune_test6.py`: the same two tests for `verify_lb6`, all passing (24/24 and 115/115).
- k = 14: also exhausted with the mod-6 lemma (N=803 infeasible, 12,601,471 nodes; N=802 coverable; `data/lb6_14_*.log`).
- k = 15: N=959 infeasible, 193,548,373 nodes, by `verify.py --deep --only 15` run to the end with the final `verify_lb6.cpp` (474 s wall,
  `data/deep15_r5.log`). It ends with exit 2 ("PARTIAL run only") by design, as the other k are skipped. An earlier build gave the same node count.
  The full `verify.py --deep` (all k ≤ 15 in one command) was then run in the final audit: exit 0, "ALL VERIFIED (deep)", same node count, k = 15 in 300.5 s,
  about 6 minutes in total on a 12-core machine (`data/verify_deep_r6.log`).
  A second, separate exhaustion of k = 15 with `verify_w.cpp` is **incomplete**: 10 of 40 slices are done, all infeasible (`python3 slices.py --check 959 15 40`
  reports INCOMPLETE). Until it is complete, k = 15 rests on the mod-6 lemma and one search design.
- k = 12, 13: also exhausted by the separately written `search.cpp`, which does not use shift exclusion.
- k = 14: also exhausted by `search3.cpp`, separate code with a different search (an extra fractional-packing bound; its
  child test is the same idea as shift exclusion): N=803 infeasible, 254,021,743 nodes, 324 s (`data/s3_14_803.log`).
- `verify_w.cpp` uses neither the parity nor the mod-6 lemma, only the weight bound above. It gives the right answer on both sides of every threshold for
  k ≤ 12 (24/24, `data/controls_w2.log`), matches the unpruned search on 115/115 cases (`data/prune_test_w2.log`), and finds N=592, k=13 infeasible
  (`data/verify_w_13.log`). It also exhausts N=803, k=14 in 10 slices (32,254,121
  nodes, 374 CPU s, `data/slices_803_14_10.jsonl`, audited by `python3 slices.py --check 803 14 10`; rerun with `python3 slices.py 803 14 10 5 2 30` after
  moving that log away). So for k ≤ 14 the lower bounds do not rest on the parity or mod-6 lemma.

## Files
verify.py + verify_lb.cpp + verify_lb6.cpp (verifier), verify_w.cpp + slices.py (separate checker, run in slices), controls_w.py, prune_test_w.py, table.json, deep.json and extra_witnesses.json (claims), crosscheck.py, prune_test.py, controls.py, prune_test6.py, controls6.py
(tests), audit_r6.py, planted_test.py (final audit), search.cpp, search3.cpp, climb.cpp, climb.py, climb15.py, local.cpp (discovery), data/ (logs)

## AI tools used
Claude (Anthropic) through Claude Code found the witnesses, wrote the proofs and programs, and did the audits, including this final one. An independent blind cross-family audit
by a different AI model, Codex (`gpt-6.3-astra`, OpenAI), was then performed in two rounds (see CODEX_AUDIT.md): it found no mathematical or
verifier defect and requested only README disclosure corrections, which have been applied. There has been no review by a human. `cadical` was used for the SAT cross-checks.

## Novelty
Only a brief search was made (web, arXiv, OEIS); it found no earlier table. The community database entry for #32 lists no OEIS sequence, and neither it nor the
formal-conjectures file mentions finite values. The erdosproblems.com page returned HTTP 403, so its remarks and its one forum post **have not been read**; check them
before posting. We therefore say "no earlier table found", not "first".

## What remains open
The o((log N)^2) question; the value of M(16) (at least 1210); and a second, lemma-free exhaustion for k = 15.
