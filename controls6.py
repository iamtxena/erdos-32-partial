"""Two-sided controls: verify_lb6 must say COVERABLE at N=M(k) and INFEASIBLE at N=M(k)+1, k<=12, against table.json."""
import json,subprocess,sys
from concurrent.futures import ThreadPoolExecutor
T=json.load(open('table.json'));J=[(T[str(k)]['M']+d,k,1-d) for k in range(1,13) for d in(0,1)]
def f(x):return x,subprocess.run(['./verify_lb6',str(x[0]),str(x[1]),'2'],capture_output=True,text=True)
bad=0
for x,r in ThreadPoolExecutor(3).map(f,J):
    ok=r.returncode==x[2];bad+=not ok;print(x[:2],r.stdout.strip(),'OK' if ok else 'BAD')
sys.exit(bad>0)
