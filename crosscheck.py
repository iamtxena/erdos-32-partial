#!/usr/bin/env python3
"""Cross-check of table.json by unrelated methods: (1) literal brute force over all k-subsets, k<=4,
(2) SAT (set cover + sequential-counter cardinality) with cadical, k<=7: UNSAT at M+1, SAT at M."""
import json,subprocess,tempfile,os
from itertools import combinations
isp=lambda m:m>1 and all(m%d for d in range(2,int(m**.5)+1))
T={int(k):v['M'] for k,v in json.load(open('table.json')).items()}
def brute(N,k):
    C=[{n for n in range(2,N+1) if isp(n-a)} for a in range(N-1)]
    return any(len(set().union(*(C[a] for a in s)))==N-1 for s in combinations(range(N-1),k))
def sat(N,k):
    m=N-1; X=lambda a:a+1; S=lambda i,j:m+i*k+j+1; cl=[]
    for n in range(2,N+1): cl.append([X(a) for a in range(n-1) if isp(n-a)])
    for i in range(m):                      # S(i,j): at least j+1 true among x_0..x_i
        cl.append([-X(i),S(i,0)])
        if i:
            for j in range(k): cl.append([-S(i-1,j),S(i,j)])
            for j in range(k-1): cl.append([-X(i),-S(i-1,j),S(i,j+1)])
            cl.append([-X(i),-S(i-1,k-1)])
    with tempfile.NamedTemporaryFile('w',suffix='.cnf',delete=False) as f:
        f.write(f'p cnf {m+m*k} {len(cl)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cl))
    r=subprocess.run(['cadical','-q','-n','-t','40',f.name],capture_output=True).returncode; os.unlink(f.name)
    return {10:True,20:False}.get(r)
for k in range(1,5): print('brute',k,T[k],brute(T[k],k),brute(T[k]+1,k),flush=True)
for k in range(1,9): print('sat',k,T[k],sat(T[k],k),sat(T[k]+1,k),flush=True)
