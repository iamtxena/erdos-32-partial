"""climb.py k N J: raise N with ./climb until INFEASIBLE; log to stdout. Every witness is rechecked directly."""
import subprocess,sys,time
k,N,J=map(int,sys.argv[1:4]); isp=lambda m:m>1 and all(m%d for d in range(2,int(m**.5)+1))
while True:
    t=time.time(); r=subprocess.run(['./climb',str(N),str(k),str(J)],stdout=subprocess.PIPE,text=True)
    print(r.stdout.strip(),f'exit={r.returncode} wall={time.time()-t:.1f}',flush=True)
    if r.returncode!=1: break
    A=[int(x) for x in r.stdout.split('A=')[1].split()]; n=2
    while any(isp(n-a) for a in A): n+=1
    assert n>N and len(A)<=k; print(f'k={k} witness reaches {n-1}: {sorted(A)}',flush=True); N=n
