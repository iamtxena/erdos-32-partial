#!/usr/bin/env python3
"""Independent verifier (does not use search.cpp or its logs).
Lower bounds: pure Python for k<=11 (--pymax), C++ port verify_lb.cpp for 12<=k<=14 (--lbmax),
verify_lb6.cpp (stronger mod-6 form of the lemma, see SUBMISSION_DRAFT.md) above that.

Claim (table.json): M(k) = max N such that some A c Z_{>=0}, |A|<=k, has every
integer n in [2,N] of the form n = p + a, p prime, a in A.
  Upper side : each listed witness is checked directly on [2,M(k)].
  Lower side : exhaustive proof that no k-set covers [2,M(k)+1].

Exhaustion. State: uncovered set U, r shifts left, set of live shifts. Pick an n in U;
some live a with n-a prime must be used; try each, deleting a tried shift from the live
set for its later siblings. Only shifts 0<=a<=N-2 matter.
Pruning lemma. An even shift a covers odd n only through odd p, and covers at most ONE
even n (n=a+2); an odd shift covers even n through odd p and at most ONE odd n (n=a+2).
So if j of the r remaining shifts are even, then
   |U_odd| <= T_even(j)+(r-j),  |U_even| <= T_odd(r-j)+j,  |U| <= T_even(j)+T_odd(r-j)
where T_q(j) is the sum of the j largest |C_a n U| over live a of parity q.
If this fails for all j in 0..r the state is infeasible.
Usage: verify.py [--jobs J] [--kmax K] [--only k ...] ; default: k in table.json; --deep: also deep.json; exit 0 only for a full run (2 = partial, 1 = failure)
"""
import json, math, sys, os, time, argparse, subprocess, tempfile
from multiprocessing import Pool
from heapq import nlargest
from concurrent.futures import ThreadPoolExecutor

def isprime(m):
    return m >= 2 and all(m % d for d in range(2, math.isqrt(m) + 1))

def setup(N):
    global C, NS, ODD, EVEN
    P = [p for p in range(2, N + 1) if isprime(p)]
    C = [sum(1 << (p + a) for p in P if p + a <= N) for a in range(N - 1)]
    NS = [[] for _ in range(N + 1)]
    for a in range(N - 1):
        for p in P:
            if p + a <= N: NS[p + a].append(a)
    ODD = sum(1 << n for n in range(3, N + 1, 2)); EVEN = sum(1 << n for n in range(2, N + 1, 2))
    return ODD | EVEN

def children(U, r, live):
    """None if pruned, otherwise the exhaustive list of (shift,newU,newlive)."""
    if r == 0: return None
    g = {a: (C[a] & U).bit_count() for a in live}
    te = nlargest(r, (x for a, x in g.items() if a % 2 == 0))
    to = nlargest(r, (x for a, x in g.items() if a % 2 == 1))
    uo, ue = (U & ODD).bit_count(), (U & EVEN).bit_count()
    for j in range(r + 1):
        E, O = sum(te[:j]), sum(to[:r - j])
        if E + r - j >= uo and O + j >= ue and E + O >= uo + ue: break
    else: return None
    best = None; V = U
    while V:
        low = V & -V; V ^= low
        c = [a for a in NS[low.bit_length() - 1] if a in g]
        if best is None or len(c) < len(best):
            best = c
            if len(c) <= 1: break
    best.sort(key=lambda a: -g[a])
    out = []; L = set(live)
    for a in best:
        L.discard(a)
        out.append((U & ~C[a], frozenset(L)))
    return out

def dfs(U, r, live):
    """returns (feasible, nodes)"""
    if U == 0: return True, 1
    ch = children(U, r, live); n = 1
    if ch is None: return False, n
    for V, L in ch:
        f, m = dfs(V, r - 1, L); n += m
        if f: return True, n
    return False, n

def work(t): return dfs(*t)

def infeasible(N, k, jobs):
    full = setup(N)
    q = [(full, k, frozenset(range(N - 1)))]; nodes = 0
    while q and len(q) < 3000 and q[0][1] > 1:       # breadth-first split
        U, r, L = q.pop(0); nodes += 1
        if U == 0: return False, nodes
        for V, M in (children(U, r, L) or []): q.append((V, r - 1, M))
    q.sort(key=lambda t: -t[0].bit_count())
    with Pool(jobs, initializer=setup, initargs=(N,)) as pool:
        for f, n in pool.imap_unordered(work, q, chunksize=4):
            nodes += n
            if f: pool.terminate(); return False, nodes
    return True, nodes

def infeasible_cpp(N, k, jobs, src):
    """Exhaustion by the C++ checker src (compiled fresh from source)."""
    here = os.path.dirname(os.path.abspath(__file__))
    with tempfile.TemporaryDirectory() as d:
        exe = os.path.join(d, 'verify_lb')
        subprocess.run(['c++', '-O3', '-march=native', '-std=c++17', '-pthread', os.path.join(here, src), '-o', exe], check=True)
        r = subprocess.run([exe, str(N), str(k), str(jobs)], capture_output=True, text=True)
    w = r.stdout.split()
    if r.returncode == 0 and w[:1] == ['INFEASIBLE']: return True, int(w[1].split('=')[1])
    if r.returncode == 1 and w[:1] == ['COVERABLE']: return False, int(w[1].split('=')[1])
    raise RuntimeError(f'checker failed: {r}')


def covers(A, N):
    return len(set(A)) == len(A) and min(A) >= 0 and all(any(isprime(n - a) for a in A) for n in range(2, N + 1))

def self_test():
    """Planted-bug self-test using exact integer arithmetic (must reject all 4 planted bugs)."""
    here = os.path.dirname(os.path.abspath(__file__))
    T = {int(k): v for k, v in json.load(open(os.path.join(here, 'table.json'))).items()}
    M5, A5 = T[5]['M'], list(T[5]['A'])
    if not covers(A5, M5): raise RuntimeError('baseline witness k=5 failed')
    inf_base, _ = infeasible(M5 + 1, 5, 1)
    if not inf_base: raise RuntimeError('baseline infeasibility k=5 failed')

    bad1 = list(A5); bad1[-1] += 1
    if covers(bad1, M5): raise RuntimeError('planted bug 1 (corrupted element) was NOT rejected')
    print('self-test 1/4 PASS: corrupted witness element rejected')

    bad2 = A5[:-1]
    if covers(bad2, M5): raise RuntimeError('planted bug 2 (dropped element) was NOT rejected')
    print('self-test 2/4 PASS: dropped witness element rejected')

    if covers(A5, M5 + 1): raise RuntimeError('planted bug 3 (false larger M) was NOT rejected')
    print('self-test 3/4 PASS: false larger M rejected')

    inf_false, _ = infeasible(M5, 5, 1)
    if inf_false: raise RuntimeError('planted bug 4 (false smaller M) was NOT rejected')
    print('self-test 4/4 PASS: false smaller M rejected (coverability detected)')

    print('SELF-TEST PASSED (4/4 planted bugs rejected)')
    return 0

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--kmax', type=int, default=99)
    ap.add_argument('--jobs', type=int, default=max(2, (os.cpu_count() or 2) - 2), help='total worker budget')
    ap.add_argument('--only', type=int, nargs='*', help='exhaust only these k')
    ap.add_argument('--deep', action='store_true', help='also exhaust the claims in deep.json (k=15, about 20 CPU minutes)')
    ap.add_argument('--pymax', type=int, default=11, help='largest k exhausted in pure Python')
    ap.add_argument('--lbmax', type=int, default=14, help='largest k given to verify_lb.cpp; larger k use verify_lb6.cpp')
    ap.add_argument('--self-test', action='store_true', help='run planted-bug self-test and exit')
    o = ap.parse_args()
    if o.self_test: return self_test()
    here = os.path.dirname(os.path.abspath(__file__))
    T = {int(k): v for k, v in json.load(open(os.path.join(here, 'table.json'))).items()}
    D = {int(k): v for k, v in json.load(open(os.path.join(here, 'deep.json'))).items()}   # long exhaustions
    if o.deep: T.update(D)
    assert sorted(T) == list(range(1, len(T) + 1)), 'gap in k'
    for k in sorted(T):                                                   # all witnesses first (fast)
        if len(T[k]['A']) != k or not covers(T[k]['A'], T[k]['M']): print(f'FAIL witness k={k}'); return 1
    for w in json.load(open(os.path.join(here, 'extra_witnesses.json'))):   # upper bounds only
        if not covers(w['A'], w['N']): print(f"FAIL extra witness N={w['N']}"); return 1
        print(f"extra witness ok: {len(w['A'])} shifts cover [2,{w['N']}]")
    todo = [k for k in sorted(T) if k <= o.kmax and (not o.only or k in o.only)]
    def one(k, jobs):
        M = T[k]['M']; t = time.time(); py = k <= o.pymax; src = 'verify_lb.cpp' if k <= o.lbmax else 'verify_lb6.cpp'
        inf, nodes = infeasible(M + 1, k, jobs) if py else infeasible_cpp(M + 1, k, jobs, src)
        print(f"k={k:2d} M={M:4d} witness ok, " + (f'no {k}-set covers [2,{M+1}]' if inf else f'FAIL: [2,{M+1}] is coverable')
              + f" ({'python' if py else src}, nodes={nodes}, {time.time()-t:.1f}s)", flush=True)
        return inf
    # Two independent lanes sharing the budget: Python k's (main thread; it sets module globals), C++ k's (subprocesses).
    pyk = [k for k in todo if k <= o.pymax]; ck = [k for k in todo if k > o.pymax]
    pj = max(1, o.jobs // 4) if ck else o.jobs; cj = max(1, o.jobs - pj) if pyk else o.jobs
    with ThreadPoolExecutor(1) as ex:
        fut = [ex.submit(one, k, cj) for k in ck]
        res = [one(k, pj) for k in pyk] + [f.result() for f in fut]        # .result() re-raises checker errors
    if not all(res): print('FAILED'); return 1
    if todo != sorted(T): print('PARTIAL run only'); return 2
    for k in sorted(set(D) - set(T)): print(f"NOT RECHECKED in this run (needs --deep): no {k}-set covers [2,{D[k]['M']+1}]")
    print('ALL VERIFIED' + (' (deep)' if o.deep else f' (k <= {max(T)})')); return 0
if __name__ == '__main__': sys.exit(main())
