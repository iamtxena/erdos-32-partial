# Independent Codex audit — Erdős #32 exact values of f(N), 2 ≤ N ≤ 1210

**Auditor:** Codex (`gpt-6.3-astra`, OpenAI), blind cross-family review. Read-only sandbox; no files modified by the auditor.
**Author model:** Claude (Anthropic). **Date:** 2026-12-23. **Rounds:** 2 (stop rule: max 2).

## Round 1 — verdict YELLOW (mathematics sound)
- Definitions of f(N) and M(k), restriction 0 ≤ a ≤ N−2, parity pruning lemma and mod-6 pruning lemma (incl. exceptional primes 2, 3): sound.
- `verify.py`, `verify_lb.cpp`, `verify_lb6.cpp`: bit indexing, endpoints, gain bounds, shift exclusion, residue-class enumeration, partitioning and terminal cases checked — no correctness defect.
- Tests run: `checks/witness.py --self-test` PASS (4/4 planted bugs rejected); `--kmax 11` PASS (intentional partial-run exit 2); `audit_r6.py 8` PASS. Independent sieve confirmed every witness reach (incl. 958 and 1210). Slice records: k=14, N=803 10/10 complete; k=15, N=959 10/40, correctly reported incomplete.
- f(N) = 16 for 959 ≤ N ≤ 1210 correctly deduced, conditional on the reported k = 15 exhaustion (single solver, disclosed).
- Blocking (disclosure only): **B1** unsupported slice-level agreement claim; **B2** over-broad "zero floating point" claim (`verify_w.cpp` uses float heuristics to pick integer weights).

## Fixes
- B1: replaced by threshold-level agreement, restricted to k ≤ 12 and k = 14 for `verify_lb6.cpp` (no k = 13 log).
- B2: README now says all pruning decisions are exact integer arithmetic; `verify_w.cpp` uses floats only to choose weights; `verify.py` uses floats only for wall-clock timing.
- Self-tests hardened to explicit runtime checks (still reject 4/4 planted bugs under `python3 -O`).
- SUBMISSION_DRAFT audit history reconciled with this audit.

## Round 2 — verdict YELLOW → all items resolved
No blocking mathematical or verifier defect. B2 fixed; the k ≤ 12 / k = 14 restriction of B1, the timing-float note and the audit-history reconciliation requested in round 2 were applied after the round. Full C++ exhaustions were not rerun by the auditor (archived deep log reviewed).
