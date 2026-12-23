# Erdős Problem #32 — Exact Values of f(N) for 2 ≤ N ≤ 1210

**Author:** Txena (Independent)  
**Problem:** [Erdős Problem #32](https://www.erdosproblems.com/32) — Minimal size $f(N) = \min\{|A| : A \subset \mathbb{Z}_{\ge 0},\ [2, N] \subseteq \mathbb{P} + A\}$ (additive complement to the primes on $[2, N]$).

## Summary of Verified Results

For each $k \in \{1, \dots, 15\}$, define
$$M(k) = \max\left\{N \ge 2 : \exists A \subset \mathbb{Z}_{\ge 0},\ |A| \le k,\ [2, N] \subseteq \mathbb{P} + A\right\}.$$

We determine $M(k)$ **exactly** for all $1 \le k \le 15$:

| $k$ | $M(k)$ | Witness $A$ ($|A|=k$, covers $[2, M(k)]$) |
|---:|---:|---|
| 1 | 3 | `[0]` |
| 2 | 8 | `[0, 1]` |
| 3 | 14 | `[0, 1, 7]` |
| 4 | 26 | `[0, 2, 3, 5]` |
| 5 | 39 | `[0, 1, 2, 5, 24]` |
| 6 | 94 | `[0, 2, 3, 4, 5, 7]` |
| 7 | 118 | `[0, 2, 3, 4, 5, 7, 93]` |
| 8 | 149 | `[0, 2, 3, 7, 18, 25, 34, 35]` |
| 9 | 179 | `[0, 2, 3, 10, 15, 18, 19, 35, 82]` |
| 10 | 302 | `[0, 1, 4, 5, 8, 9, 72, 73, 86, 87]` |
| 11 | 395 | `[0, 1, 2, 4, 5, 9, 58, 73, 77, 104, 216]` |
| 12 | 534 | `[0, 1, 2, 5, 6, 8, 9, 55, 59, 63, 64, 166]` |
| 13 | 591 | `[0, 1, 3, 4, 7, 11, 22, 32, 75, 96, 104, 107, 370]` |
| 14 | 802 | `[0, 1, 7, 8, 9, 26, 32, 36, 41, 59, 95, 108, 243, 310]` |
| 15 | 958 | `[0, 1, 2, 8, 9, 10, 16, 17, 63, 79, 174, 175, 333, 341, 532]` |

Together with the 16-shift witness covering $[2, 1210]$:
$$A_{16} = \{0, 2, 3, 4, 5, 6, 7, 76, 78, 79, 111, 133, 194, 196, 219, 221\},$$
this determines the exact value of $f(N)$ for **every integer $2 \le N \le 1210$**:
With $M(0) = 1$,
$$f(N) = \min\{k \ge 1 : M(k) \ge N\} \quad (2 \le N \le 958), \qquad f(N) = 16 \quad (959 \le N \le 1210).$$

Full details, mathematical proofs of the parity and mod-6 pruning lemmas, and tables are in `SUBMISSION_DRAFT.md`.

## Reproducibility & Exact Verification

All mathematical pruning and witness-checking decisions use **exact integer arithmetic** (`verify.py`, `verify_lb.cpp`, `verify_lb6.cpp`, and `audit_r6.py` use no floating point in any mathematical decision — `verify.py` uses floats only for wall-clock timing output; the auxiliary weighted cross-check `verify_w.cpp` uses floating-point heuristics only to choose nonnegative integer weights, while every pruning inequality is evaluated in exact integer arithmetic):

```bash
# 1. Planted-bug self-test (must reject 4/4 planted bugs)
python3 checks/witness.py --self-test

# 2. Fast verification: all witnesses (k=1..16) + pure-Python exhaustive lower bounds for k=1..11 (exits 2 by design for partial run)
python3 checks/witness.py --kmax 11

# 3. Full default verification (k=1..14 exact bounds + k=15,16 witnesses; compiles verify_lb.cpp fresh)
python3 checks/witness.py

# 4. Full deep verification including k=15 lower bound via verify_lb6.cpp (~20 CPU minutes)
python3 checks/witness.py --deep

# 5. Definition-only independent audit (no pruning lemmas, k=1..8)
python3 audit_r6.py 8

# 6. Planted-solution soundness test of C++ pruning code (verify_lb.cpp & verify_lb6.cpp) + mutant checks
python3 planted_test.py
```

## Lean 4 check of the witnesses

`Challenge.lean` states, and `Solution.lean` proves, that each of the 16 listed witnesses covers its range: the `k`-shift witnesses for `k = 1..15` cover `[2, M(k)]`, and the 16-shift witness covers `[2, 1210]`. Both files are standalone Lean 4 (no Mathlib). The proofs use `decide`, with no `sorry` and no `native_decide`, and none of the theorems depends on any axiom. `Solution.lean` also includes a negative control: dropping a shift from the `k = 2` witness makes the coverage check fail.

```bash
lean Challenge.lean -o Challenge.olean
LEAN_PATH=. lean Solution.lean
```

Scope: this Lean check certifies only the upper side, that the witnesses cover their ranges. It does not formalize the lower bounds (that no smaller set covers further), which rest on the exhaustive search programs described above.

## Scope and limitations

- **Partial result only:** This work determines exact finite values of $f(N)$ for $2 \le N \le 1210$ (and $M(k)$ for $1 \le k \le 15$). It does **not** resolve the asymptotic conjecture of Erdős Problem #32 ($|A \cap [1, N]| = o((\log N)^2)$).
- **Solver independence:**
  - Upper bounds ($M(k)$ witnesses for $k \le 15$ and the 16-shift cover of $[2, 1210]$) are verified directly from the definition in exact integer arithmetic by both `verify.py` and the independent sieve checker `audit_r6.py`.
  - Lower bounds for $1 \le k \le 14$ have **dual independent solver verification** (`verify.py` pure Python for $k \le 11$; `verify_lb.cpp` and `verify_w.cpp` — plus `verify_lb6.cpp` on $k \in \{12, 14\}$ — for $12 \le k \le 14$).
  - The lower bound $M(15) < 959$ (no 15-shift cover of $[2, 959]$) is certified by `verify_lb6.cpp` (a single C++ solver using the mod-6 pruning lemma, validated by `planted_test.py`, `controls6.py`, `prune_test6.py`, and threshold-level feasibility/infeasibility agreement with `verify_lb.cpp` and `verify_w.cpp` on $k \le 12$ and $k = 14$ (the saved logs contain no `verify_lb6.cpp` run at $k = 13$); an independent `verify_w.cpp` slice cross-check at $k = 15$ is 10/40 slices complete and transparently reported as incomplete in `SUBMISSION_DRAFT.md`).
- **Conventions:** Shifts are restricted to $A \subset \mathbb{Z}_{\ge 0}$, covering $[2, N]$ by $p + a$ with $p \in \mathbb{P}$ and $a \in A$.

- **Independent audit:** An independent blind cross-family referee audit was performed by Codex (`gpt-6.3-astra`, recorded in `CODEX_AUDIT.md`), verifying the mathematical soundness of the parity and mod-6 pruning lemmas, C++ implementations, and exact witness checks; it found no mathematical or verifier defect, and its two disclosure corrections are applied in this README.
