"""Lemma-free test of verify_lb6 prunes on EVERY threshold neighbourhood: for each k<=5 and every N in [2,M(k)+6], compare
./verify_lb6 with a plain unpruned exhaustive search (branch on largest uncovered n over all shifts, no lemma, no exclusion)."""
import subprocess,json,sys
from functools import lru_cache
isp=lambda m:m>1 and all(m%d for d in range(2,int(m**.5)+1))
T=json.load(open('table.json')); bad=n=0
for k in range(1,6):
    for N in range(2,T[str(k)]['M']+7):
        C=[sum(1<<m for m in range(2,N+1) if isp(m-a)) for a in range(N-1)]
        @lru_cache(None)
        def f(U,r):
            if not U: return True
            if not r: return False
            m=U.bit_length()-1
            return any(f(U&~C[a],r-1) for a in range(m-1) if C[a]>>m&1)
        full=(1<<N+1)-4
        want=1 if f(full,k) else 0
        got=subprocess.run(['./verify_lb6',str(N),str(k),'1'],capture_output=True).returncode
        n+=1; bad+=got!=want
        if got!=want: print('BAD',N,k,got,want)
print(f'{n} (N,k) pairs compared, {bad} disagreements'); sys.exit(bad>0)
