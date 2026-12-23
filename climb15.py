"""climb15.py EXE k N J: raise N with EXE (verify_lb interface) until INFEASIBLE; every witness is rechecked directly."""
import subprocess,sys,time
exe=sys.argv[1]; k,N,J=map(int,sys.argv[2:5]); isp=lambda m:m>1 and all(m%d for d in range(2,int(m**.5)+1))
while True:
    t=time.time(); r=subprocess.run([exe,str(N),str(k),str(J)],stdout=subprocess.PIPE,text=True)
    print(f'N={N} k={k}',r.stdout.strip(),f'exit={r.returncode} wall={time.time()-t:.1f}',flush=True)
    if r.returncode!=1: break
    A=[int(x) for x in r.stdout.split('A=')[1].split()]; n=2
    while any(isp(n-a) for a in A): n+=1
    assert n>N and len(A)<=k; print(f'k={k} witness reaches {n-1}: {sorted(A)}',flush=True); N=n
