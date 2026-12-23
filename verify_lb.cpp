// Independent exhaustion checker (shares no code with search.cpp / search3.cpp).
// verify_lb N k J : exit 0 iff no set of <=k shifts a>=0 covers [2,N] by a+primes; exit 1 if coverable (prints it); 2 usage.
//
// State: uncovered set U, r shifts left, live shifts (those not yet excluded).
//  (P) Parity lemma (SUBMISSION_DRAFT.md) with exact top gains |(a+P) n U|. Gains only shrink as U shrinks, so with
//      shifts sorted by an older gain (an upper bound) the scan stops once that bound is <= the current r-th best.
//  (C) Child test: the parity lemma for (U minus a+P, r-1) using this state's gains as upper bounds. If it fails, a is
//      in no solution of this state, so a is excluded from the whole subtree. Applied to all live shifts, then the
//      top sums are recomputed from the surviving shifts and (P),(C) repeated until stable.
//  (B) Branch: some live shift covering a chosen uncovered n must be used; try each, excluding earlier ones.
// Storage: U is split by parity, U.h[q] holds bit n>>1 for n = q mod 2. A shift a of parity q covers, through odd
// primes, only n of parity 1-q (mask Big[a]), and through p=2 the single n=a+2 of parity q.
#include <array>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
constexpr int WD=8, LIM=128*WD; typedef array<uint64_t,WD> Half; struct Set{Half h[2];};
int N; vector<Half> Big; vector<vector<int>> NS; atomic<bool> hit{false}; atomic<long long> total{0}; mutex mu; vector<int> sol;
static inline int both(const Half&a,const Half&b){int s=0;for(int i=0;i<WD;i++)s+=__builtin_popcountll(a[i]&b[i]);return s;}
static inline int size(const Set&a){return both(a.h[0],a.h[0])+both(a.h[1],a.h[1]);}
static inline int point(const Set&U,int a){int n=a+2;return U.h[n&1][n>>7]>>((n>>1)&63)&1;}
static inline Set sub(const Set&U,int a){Set c=U;int q=a&1,n=a+2;for(int i=0;i<WD;i++)c.h[1-q][i]&=~Big[a][i];c.h[q][n>>7]&=~(1ull<<((n>>1)&63));return c;}
struct It{int16_t g,a;}; typedef vector<It> List; // sorted by g descending; g >= true gain
struct St{Set U;List l[2];int r;vector<int> ch;};
void report(const vector<int>&c){lock_guard<mutex> g(mu);if(!hit){sol=c;hit=true;}}
bool prime(int m){if(m<2)return false;for(int d=2;d*d<=m;d++)if(m%d==0)return false;return true;}
bool lemma(const int T[2][33],int r,int uo,int ue){for(int j=0;j<=r;j++)if(T[0][j]+r-j>=uo&&T[1][r-j]+j>=ue&&T[0][j]+T[1][r-j]>=uo+ue)return true;return false;}
struct Scratch{int16_t G[LIM],H[LIM];int c[LIM+1];List tmp;Scratch(){fill(G,G+LIM,-1);}}; // G = exact gain (-1: not live), H = its odd part
// false if the state is dead. Otherwise nl = live lists with exact gains, br = shifts to branch on.
bool node(const Set&U,const List l[2],int r,List nl[2],List&br){
  int ue=both(U.h[0],U.h[0]),uo=both(U.h[1],U.h[1]),T[2][33];
  for(int q=0;q<2;q++){int top[33]={0}; // descending, top[r-1] = r-th best so far
    for(const It&x:l[q]){if(x.g<=top[r-1])break; int g=both(Big[x.a],U.h[1-q])+point(U,x.a); if(g>top[r-1]){int i=r-1;while(i>0&&top[i-1]<g){top[i]=top[i-1];i--;}top[i]=g;}}
    T[q][0]=0;for(int j=0;j<r;j++)T[q][j+1]=T[q][j]+top[j];}
  if(!lemma(T,r,uo,ue))return false;
  static thread_local Scratch S; auto&G=S.G; auto&H=S.H; auto&tmp=S.tmp;
  for(int q=0;q<2;q++){tmp.clear();int mx=0;
    for(const It&x:l[q]){int b=both(Big[x.a],U.h[1-q]),p=point(U,x.a),g=b+p;if(g){tmp.push_back({(int16_t)g,x.a});H[x.a]=q?p:b;mx=max(mx,g);}}
    fill(S.c,S.c+mx+2,0);for(const It&x:tmp)S.c[x.g]++; int at=0;for(int g=mx;g>0;g--){int c=S.c[g];S.c[g]=at;at+=c;} // counting sort, descending, stable
    nl[q].resize(tmp.size());for(const It&x:tmp)nl[q][S.c[x.g]++]=x;}
  for(bool ch=true;ch;){ch=false; // apply (C) to all live shifts until nothing changes
    for(int q=0;q<2;q++){List&v=nl[q];size_t o=0;for(const It&x:v){int h=H[x.a];if(lemma(T,r-1,uo-h,ue-(x.g-h)))v[o++]=x;}
      if(o<v.size()){v.resize(o);ch=true;}}
    if(ch){for(int q=0;q<2;q++)for(int j=0;j<r;j++)T[q][j+1]=T[q][j]+(j<(int)nl[q].size()?nl[q][j].g:0);if(!lemma(T,r,uo,ue))return false;}}
  for(int q=0;q<2;q++)for(const It&x:nl[q])G[x.a]=x.g;
  int bn=0,bc=1<<30;for(int n=N;n>=2&&bc;n--)if(U.h[n&1][n>>7]>>((n>>1)&63)&1){int c=0;for(int a:NS[n]){c+=G[a]>0;if(c>=bc)break;}if(c<bc){bc=c;bn=n;}}
  br.clear();for(int a:NS[bn])if(G[a]>0)br.push_back({G[a],(int16_t)a});
  for(int q=0;q<2;q++)for(const It&x:nl[q])G[x.a]=-1;
  stable_sort(br.begin(),br.end(),[](const It&x,const It&y){return x.g>y.g;});return true;}
void drop(List l[2],int a){List&v=l[a&1];v.erase(find_if(v.begin(),v.end(),[&](const It&x){return x.a==a;}));}
struct Work{List nl[33][2],br[33];vector<int> ch;long long n=0;
  void rec(const Set&U,const List l[2],int r){n++;if(hit)return;int m=size(U);if(!m){report(ch);return;}if(r==0)return;
    if(r==1){for(int q=0;q<2;q++)for(const It&x:l[q]){if(x.g<m)break;if(both(Big[x.a],U.h[1-q])+point(U,x.a)==m){ch.push_back(x.a);report(ch);return;}}return;}
    if(!node(U,l,r,nl[r],br[r]))return;
    for(const It&x:br[r]){drop(nl[r],x.a);ch.push_back(x.a);rec(sub(U,x.a),nl[r],r-1);if(hit)return;ch.pop_back();}}};
int main(int c,char**v){if(c<4)return 2;N=atoi(v[1]);int k=atoi(v[2]),J=atoi(v[3]);if(N<2||N>=LIM||k<1||k>32||J<1)return 2;
  Big.assign(N-1,Half{});NS.resize(N+1);St s;s.U=Set{};s.r=k;
  for(int n=2;n<=N;n++)s.U.h[n&1][n>>7]|=1ull<<((n>>1)&63);
  for(int a=0;a<=N-2;a++){s.l[a&1].push_back({(int16_t)LIM,(int16_t)a});for(int n=a+2;n<=N;n++)if(prime(n-a)){if(n>a+2)Big[a][n>>7]|=1ull<<((n>>1)&63);NS[n].push_back(a);}}
  vector<St> q{s};while(!hit&&q.size()&&q.size()<20000&&q[0].r>2){vector<St> z;for(St&x:q){total++;if(!size(x.U)){report(x.ch);break;}List nl[2],br;if(!node(x.U,x.l,x.r,nl,br))continue;
    for(const It&b:br){drop(nl,b.a);z.push_back(St{sub(x.U,b.a),{nl[0],nl[1]},x.r-1,x.ch});z.back().ch.push_back(b.a);}}q.swap(z);}
  atomic<size_t> i{0};vector<thread> T;for(int t=0;t<J;t++)T.emplace_back([&]{Work w;size_t x;while(!hit&&(x=i++)<q.size()){w.ch=q[x].ch;w.rec(q[x].U,q[x].l,q[x].r);if(x%4000==0)fprintf(stderr,"%zu/%zu\n",x,q.size());}total+=w.n;});for(auto&t:T)t.join();
  printf("%s nodes=%lld",hit?"COVERABLE":"INFEASIBLE",(long long)total);if(hit){sort(sol.begin(),sol.end());printf(" A=");for(int a:sol)printf("%d ",a);}puts("");return hit?1:0;}
