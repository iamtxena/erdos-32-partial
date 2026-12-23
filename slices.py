"""Second, separate exhaustion of (N,k) by verify_w.cpp in S independent slices, resumable.
usage: slices.py N k S workers threads ITER   (run; skips slices already logged)   |   slices.py --check N k S
Each finished slice appends one JSON line to data/slices_N_k_S.jsonl. --check exits 0 iff every slice 0..S-1 is recorded as
SLICE_INFEASIBLE, all with the same subproblem list (count, hash, ITER) and the same sha256 of verify_w.cpp as on disk.
--check audits the log only; it does not redo the search."""
import sys,json,os,subprocess,hashlib,time,threading
from concurrent.futures import ThreadPoolExecutor
os.chdir(os.path.dirname(os.path.abspath(__file__)))
chk=sys.argv[1]=='--check';a=list(map(int,sys.argv[2 if chk else 1:]));N,k,S=a[:3];log=f'data/slices_{N}_{k}_{S}.jsonl'
sha=hashlib.sha256(open('verify_w.cpp','rb').read()).hexdigest()
rows=[json.loads(l) for l in open(log)] if os.path.exists(log) else []
def check():
    R=[json.loads(l) for l in open(log)];ok=[r for r in R if r['sha']==sha and r['rc']==3 and r['out'].startswith('SLICE_INFEASIBLE')]
    done={r['slice'] for r in ok};same=len({(r['iter'],r['out'].split('subproblems=')[1]) for r in ok})==1
    good=done==set(range(S)) and same and len(ok)==len(R)
    print(f"(N,k)=({N},{k}): {len(done)}/{S} slices infeasible, consistent={same}, nodes={sum(int(r['out'].split('nodes=')[1].split()[0]) for r in ok)}, cpu={sum(r['cpu'] for r in ok):.0f}s ->",'COMPLETE' if good else 'INCOMPLETE');return good
if chk: sys.exit(0 if check() else 1)
W,J,IT=a[3:6];exe=f'/tmp/verify_w_{sha[:12]}';subprocess.run(['c++','-O3','-march=native','-std=c++17','-pthread','verify_w.cpp','-o',exe],check=True)
have={r['slice'] for r in rows if r['sha']==sha and r['iter']==IT and r['rc']==3};mu=threading.Lock()
def f(s):
    t=time.time();p=subprocess.Popen([exe,*map(str,(N,k,J,IT,S,s))],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True);out=p.stdout.read().strip();_,st,ru=os.wait4(p.pid,0);rc=os.waitstatus_to_exitcode(st)
    with mu,open(log,'a') as h:h.write(json.dumps(dict(slice=s,iter=IT,rc=rc,out=out,cpu=round(ru.ru_utime,1),wall=round(time.time()-t,1),sha=sha))+'\n')
list(ThreadPoolExecutor(W).map(f,[s for s in range(S) if s not in have]));sys.exit(0 if check() else 1)
