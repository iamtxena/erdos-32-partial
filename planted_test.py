"""Planted-solution soundness test of the pruning code used for k>=12, at full problem size.
For a known cover A of [2,N] and every S subset of A, the state (U=[2,N] minus cover(S), r=|A|-|S|, all shifts live) is solved by A\\S.
So node() must return true and must keep every shift of A\\S that still covers something of U. Also random planted states:
random A0 of r shifts, U = everything A0 covers. Mutants (one bound tightened by 1) must be caught, or the test has no power."""
import json,subprocess,sys,os,tempfile
from concurrent.futures import ThreadPoolExecutor
T={int(k):v for f in('table.json','deep.json') for k,v in json.load(open(f)).items()}
COMMON=r'''
#include <random>
int main(int c,char**v){N=atoi(v[1]);vector<int>A;for(int i=2;i<c;i++)A.push_back(atoi(v[i]));INIT
 long long st=0,bad=0;auto test=[&](const SET&U,const vector<int>&R,int r){if(r<2||!SIZE(U))return;st++;bool ok=true;vector<char> in(N+1,0);
  NODE if(ok)for(int a:R)if(SIZE(sub(U,a))<SIZE(U)&&!in[a])ok=false;bad+=!ok;};
 int k=A.size();for(int m=0;m<1<<k;m++){SET U=FULL;vector<int>R;for(int i=0;i<k;i++)if(m>>i&1)U=sub(U,A[i]);else R.push_back(A[i]);test(U,R,R.size());}
 mt19937 g(1);for(int i=0;i<6000;i++){int r=2+g()%9;vector<int>R;SET Z=FULL;int span=(i%3==0)?N-1:(i%3==1)?60:300;while((int)R.size()<r){int a=g()%min(span,N-1);if(find(R.begin(),R.end(),a)==R.end()){R.push_back(a);Z=sub(Z,a);}}
  SET U=FULL;MINUS test(U,R,r);}
 printf("states=%lld violations=%lld\n",st,bad);return bad!=0;}'''
I6='''for(int r=1;r<=R6;r++)for(int a=0;a<=r;a++)for(int b=0;a+b<=r;b++)for(int e=0;a+b+e<=r;e++)for(int f=0;a+b+e+f<=r;f++)for(int h=0;a+b+e+f+h<=r;h++){Dist d;int z[6]={a,b,e,f,h,r-a-b-e-f-h};for(int i=0;i<6;i++)d.n[i]=z[i];D[r].push_back(d);}
 Bk.assign(N-1,{});NS.resize(N+1);Set FULL{};Live LV;for(int n=2;n<=N;n++)FULL.c[n%6][(n/6)>>6]|=1ull<<((n/6)&63);
 for(int a=0;a<=N-2;a++){LV.l[a%6].push_back({(int16_t)LIM,(int16_t)a});for(int n=a+2;n<=N;n++)if(prime(n-a)){NS[n].push_back(a);int p=n-a,i=n/6;if(p>3)Bk[a][p%6==1?0:1][i>>6]|=1ull<<(i&63);}}'''
N6='Live nl;List br;ok=node(U,LV,r,nl,br);for(auto&l:nl.l)for(auto&x:l)in[x.a]=1;'
I2='''Big.assign(N-1,Half{});NS.resize(N+1);Set FULL{};List LV[2];for(int n=2;n<=N;n++)FULL.h[n&1][n>>7]|=1ull<<((n>>1)&63);
 for(int a=0;a<=N-2;a++){LV[a&1].push_back({(int16_t)LIM,(int16_t)a});for(int n=a+2;n<=N;n++)if(prime(n-a)){if(n>a+2)Big[a][n>>7]|=1ull<<((n>>1)&63);NS[n].push_back(a);}}'''
N2='List nl[2],br;ok=node(U,LV,r,nl,br);for(int q=0;q<2;q++)for(auto&x:nl[q])in[x.a]=1;'
V6=dict(src='verify_lb6.cpp',init=I6,node=N6,minus='for(int t=0;t<6;t++)for(int i=0;i<W;i++)U.c[t][i]&=~Z.c[t][i];')
V2=dict(src='verify_lb.cpp',init=I2,node=N2,minus='for(int t=0;t<2;t++)for(int i=0;i<WD;i++)U.h[t][i]&=~Z.h[t][i];')
JOBS=[('verify_lb6',V6,None),('verify_lb',V2,None),
 ('mutant lb6: p=3 term dropped',V6,('+n[(t+3)%6]-u[t]','-u[t]')),
 ('mutant lb6: exclusion of g1 one too strict',V6,('K[c][0][j]-K[c][0][j-1]-sl[up(c)]','K[c][0][j]-K[c][0][j-1]-sl[up(c)]+1')),
 ('mutant lb: child test one too strict',V2,('lemma(T,r-1,uo-h,','lemma(T,r-1,uo-h+1,'))]
def run(j):
    name,V,mut=j; s=open(V['src']).read().replace('int main(','int old_main(',1)
    if mut: assert s.count(mut[0])==1,name; s=s.replace(*mut)
    s+=COMMON.replace('INIT',V['init']).replace('NODE',V['node']).replace('MINUS',V['minus']).replace('SIZE','size').replace('SET','Set')
    with tempfile.TemporaryDirectory() as d:
        open(d+'/t.cpp','w').write(s); subprocess.run(['c++','-O3','-march=native','-std=c++17','-w','-o',d+'/t',d+'/t.cpp'],check=True)
        out=[(k,subprocess.run([d+'/t',str(T[k]['M']),*map(str,T[k]['A'])],capture_output=True,text=True)) for k in (12,13,14,15)]
    if any(r.returncode not in(0,1) or not r.stdout for _,r in out): return name,None,False
    bad=any(r.returncode for _,r in out); return name,[(k,r.stdout.strip()) for k,r in out],bad==(mut is not None)
allok=True
with ThreadPoolExecutor(3) as ex:
    for name,o,ok in ex.map(run,JOBS): print('OK ' if ok else 'BAD',name,o,flush=True); allok&=ok
print('PLANTED TEST','PASSED' if allok else 'FAILED'); sys.exit(not allok)
