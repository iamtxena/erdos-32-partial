// search2 N k threads [seconds]: exhaustive test whether some k shifts a>=0 cover [2,N] by a+primes.
// Prunes: parity-count lemma + dual (fractional packing) bound, integer arithmetic. exit 0 INFEASIBLE, 1 COVERABLE, 3 TIMEOUT.
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std; typedef uint64_t u64;
#ifndef W
#define W 13
#endif
struct B{u64 w[W]={0};};
static inline int cnt(const B&a,const B&b){int s=0;for(int i=0;i<W;i++)s+=__builtin_popcountll(a.w[i]&b.w[i]);return s;}
static inline bool none(const B&a){u64 x=0;for(int i=0;i<W;i++)x|=a.w[i];return !x;}
static inline B minus_(const B&a,const B&b){B c;for(int i=0;i<W;i++)c.w[i]=a.w[i]&~b.w[i];return c;}
const int MX=64*W; const u64 L=1ull<<40; // weights floor(L/g): rounding down keeps the bound valid
int N; vector<B> C; vector<vector<short>> NS; B Odd; atomic<int> hit{0},stop_{0}; mutex mu; vector<int> sol;
static chrono::steady_clock::time_point t0; static double lim=1e18;
static double el(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
struct St{B U;vector<short> live;vector<int> ch;int r;};
struct Ctx{vector<short> dropped;u64 nodes=0,pc=0,pd=0,dep[32]={0};
 void rep(const vector<int>&c){lock_guard<mutex>l(mu);if(!hit){hit=1;sol=c;}}
 // returns surviving children (shift, order) of a state; false if pruned
 bool expand(const B&U,const vector<short>&live,int r,vector<pair<short,short>>&br){
  dropped.clear(); nodes++; dep[r]++; short g[MX]; int h[2][MX+1]; int mx[2]={0,0}; int m=live.size();
  for(int i=0;i<N;i++)g[i]=-1; int all=cnt(U,U),uo=cnt(U,Odd),ue=all-uo;
  static thread_local vector<short> bk[MX+1]; int top=0;
  for(int i=0;i<m;i++){int a=live[i],x=cnt(C[a],U);g[a]=x;if(x){bk[x].push_back(a);top=max(top,x);}}
  int pre[2][32]; int j0[2]={0,0}; pre[0][0]=pre[1][0]=0;
  for(int x=top;x>0&&(j0[0]<r||j0[1]<r);x--)for(short a:bk[x]){int q=a&1;if(j0[q]<r){pre[q][j0[q]+1]=pre[q][j0[q]]+x;j0[q]++;}}
  for(int q=0;q<2;q++)while(j0[q]<r){pre[q][j0[q]+1]=pre[q][j0[q]];j0[q]++;}
  bool ok=false; for(int j=0;j<=r&&!ok;j++)ok=pre[0][j]+r-j>=uo&&pre[1][r-j]+j>=ue&&pre[0][j]+pre[1][r-j]>=all;
  if(!ok)pc++;
  else { B R=U; int left=all; u64 s=0; const u64 lim=(u64)r*L;
   for(int x=top;x>0&&left&&s<=lim;x--){u64 w=L/x;for(short a:bk[x]){int c=cnt(C[a],R);if(c){s+=c*w;left-=c;R=minus_(R,C[a]);if(!left||s>lim)break;}}}
   if(left||s>lim){ok=false;pd++;} } // left>0 with s<=lim: some n has no live shift
  for(int x=1;x<=top;x++)bk[x].clear();
  if(!ok)return false;
  int bn=0,bc=1<<30; for(int i=0;i<W;i++){u64 z=U.w[i];while(z){int n=i*64+__builtin_ctzll(z);z&=z-1;int c=0;for(short a:NS[n])c+=g[a]>=0;if(c<bc){bc=c;bn=n;}}}
  br.clear();for(short a:NS[bn])if(g[a]>=0)br.push_back({(short)-g[a],a}); sort(br.begin(),br.end());
  // child test with the parent's (upper bound) gains: same parity-count lemma applied to U\(a+P) with r-1 shifts
  size_t o=0;for(auto&p:br){int a=p.second;int co=0,ct=-p.first;for(int i=0;i<W;i++)co+=__builtin_popcountll(C[a].w[i]&U.w[i]&Odd.w[i]);
   int xo=uo-co,xe=ue-(ct-co);bool f=false;for(int j=0;j<r&&!f;j++)f=pre[0][j]+r-1-j>=xo&&pre[1][r-1-j]+j>=xe&&pre[0][j]+pre[1][r-1-j]>=xo+xe;
   if(f)br[o++]=p;else dropped.push_back(a);}
  br.resize(o);
  return true;}
 void strip(vector<short>&l){if(dropped.size())l.erase(remove_if(l.begin(),l.end(),[&](short a){return find(dropped.begin(),dropped.end(),a)!=dropped.end();}),l.end());}
 void rec(const B&U,const vector<short>&live,int r,vector<int>&ch){
  if(hit||stop_)return; if(r>=3&&el()>lim){stop_=1;return;} if(none(U)){rep(ch);return;} if(!r)return;
  if(r==1){for(short a:live)if(none(minus_(U,C[a]))){ch.push_back(a);rep(ch);return;}return;}
  vector<pair<short,short>> br; if(!expand(U,live,r,br))return; vector<short> l=live;strip(l);
  for(auto&p:br){short a=p.second;l.erase(find(l.begin(),l.end(),a));ch.push_back(a);rec(minus_(U,C[a]),l,r-1,ch);ch.pop_back();if(hit||stop_)return;}}
};
bool prime(int m){if(m<2)return false;for(int d=2;d*d<=m;d++)if(m%d==0)return false;return true;}
int main(int c,char**v){N=atoi(v[1]);int k=atoi(v[2]),J=atoi(v[3]);if(c>4)lim=atof(v[4]); if(N>=MX){puts("N too large");return 2;}
 C.resize(N);NS.resize(N+1);St s;s.r=k;for(int n=2;n<=N;n++){s.U.w[n/64]|=1ull<<(n%64);if(n&1)Odd.w[n/64]|=1ull<<(n%64);}
 for(int a=0;a<=N-2;a++){s.live.push_back(a);for(int n=a+2;n<=N;n++)if(prime(n-a)){C[a].w[n/64]|=1ull<<(n%64);NS[n].push_back(a);}}
 t0=chrono::steady_clock::now();
 vector<St> q{s};Ctx M; while(q.size()<20000&&q.size()&&q[0].r>3&&!hit){vector<St> z;for(auto&x:q){if(none(x.U)){M.rep(x.ch);break;}vector<pair<short,short>> br;if(!M.expand(x.U,x.live,x.r,br))continue;auto l=x.live;M.strip(l);for(auto&p:br){short a=p.second;l.erase(find(l.begin(),l.end(),a));St y;y.U=minus_(x.U,C[a]);y.live=l;y.ch=x.ch;y.ch.push_back(a);y.r=x.r-1;z.push_back(std::move(y));}}q.swap(z);}
 {unsigned long long x=12345;for(size_t i=q.size();i>1;i--){x=x*6364136223846793005ull+1442695040888963407ull;swap(q[i-1],q[(x>>33)%i]);}}
 atomic<u64> dep[32]={};atomic<size_t> ix{0},dn{0};atomic<u64> nd{M.nodes},pc{M.pc},pd{M.pd};vector<thread> T;
 for(int t=0;t<J;t++)T.emplace_back([&]{Ctx x;size_t i;while(!hit&&!stop_&&(i=ix++)<q.size()){auto ch=q[i].ch;x.rec(q[i].U,q[i].live,q[i].r,ch);if(!stop_)dn++;if(el()>lim)stop_=1;size_t d=dn;if(d%1000==0){fprintf(stderr,"%zu/%zu %.0fs\n",d,q.size(),el());}}for(int i=0;i<32;i++)dep[i]+=x.dep[i];nd+=x.nodes;pc+=x.pc;pd+=x.pd;});
 for(auto&t:T)t.join();
 const char*o=hit?"COVERABLE":dn<q.size()?"TIMEOUT":"INFEASIBLE";
 printf("%s N=%d k=%d nodes=%llu prune_parity=%llu prune_dual=%llu subproblems=%zu/%zu wall=%.1f",o,N,k,(unsigned long long)nd,(unsigned long long)pc,(unsigned long long)pd,(size_t)dn,q.size(),el());
 printf(" by_r:");for(int i=2;i<=k&&i<32;i++)printf(" %llu",(unsigned long long)dep[i]);
 if(hit){sort(sol.begin(),sol.end());printf(" A=");for(int a:sol)printf("%d ",a);}puts("");return hit?1:dn<q.size()?3:0;}
