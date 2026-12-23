// climb.cpp: verify_lb.cpp plus witness printing (discovery tool; generated from verify_lb.cpp, not used by verify.py)
// Independent exhaustion checker (shares no code with search.cpp / search3.cpp).
// verify_lb N k J : exit 0 iff no set of <=k shifts a>=0 covers [2,N] by a+primes; exit 1 if coverable; 2 usage.
//
// State: uncovered set U, r shifts left, live shifts (those not yet excluded).
//  (P) Parity lemma (SUBMISSION_DRAFT.md) with exact top gains |(a+P) n U|. Gains only shrink as U shrinks, so with
//      shifts sorted by an older gain (an upper bound) the scan stops once that bound is <= the current r-th best.
//  (C) Child test: the parity lemma for (U minus a+P, r-1) using this state's gains as upper bounds. If it fails, a is
//      in no solution of this state, so a is excluded from the whole subtree. Applied to all live shifts, then the
//      top sums are recomputed from the surviving shifts and (P),(C) repeated until stable.
//  (B) Branch: some live shift covering a chosen uncovered n must be used; try each, excluding earlier ones.
#include <array>
#include <vector>
#include <thread>
#include <atomic>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
constexpr int WD=16, LIM=64*WD; typedef array<uint64_t,WD> Set;
int N; vector<Set> C; vector<vector<int>> NS; Set Odd{}; atomic<bool> hit{false}; atomic<long long> total{0};
static inline int both(const Set&a,const Set&b){int s=0;for(int i=0;i<WD;i++)s+=__builtin_popcountll(a[i]&b[i]);return s;}
static inline int both3(const Set&a,const Set&b,const Set&c){int s=0;for(int i=0;i<WD;i++)s+=__builtin_popcountll(a[i]&b[i]&c[i]);return s;}
static inline bool empty(const Set&a){uint64_t x=0;for(uint64_t y:a)x|=y;return x==0;}
static inline Set sub(const Set&a,const Set&b){Set c;for(int i=0;i<WD;i++)c[i]=a[i]&~b[i];return c;}
struct It{int16_t g,a;}; typedef vector<It> List; // sorted by g descending; g >= true gain
struct St{Set U;List l[2];int r;vector<int> ch;};
#include <mutex>
mutex mu;vector<int> sol;void rep(const vector<int>&c){lock_guard<mutex> g(mu);if(!hit){sol=c;hit=true;}}
bool prime(int m){if(m<2)return false;for(int d=2;d*d<=m;d++)if(m%d==0)return false;return true;}
bool lemma(const int T[2][33],int r,int uo,int ue){for(int j=0;j<=r;j++)if(T[0][j]+r-j>=uo&&T[1][r-j]+j>=ue&&T[0][j]+T[1][r-j]>=uo+ue)return true;return false;}
// false if the state is dead. Otherwise nl = live lists with exact gains, br = shifts to branch on.
bool node(const Set&U,const List l[2],int r,List nl[2],List&br){
  int uo=both(U,Odd),ue=both(U,U)-uo,T[2][33];
  for(int q=0;q<2;q++){int top[33]={0}; // descending, top[r-1] = r-th best so far
    for(const It&x:l[q]){if(x.g<=top[r-1])break; int g=both(C[x.a],U); if(g>top[r-1]){int i=r-1;while(i>0&&top[i-1]<g){top[i]=top[i-1];i--;}top[i]=g;}}
    T[q][0]=0;for(int j=0;j<r;j++)T[q][j+1]=T[q][j]+top[j];}
  if(!lemma(T,r,uo,ue))return false;
  thread_local vector<int> G,H; G.assign(LIM,-1); H.resize(LIM); // G = exact gain (-1: not live), H = its odd part
  for(int q=0;q<2;q++){nl[q].clear();for(const It&x:l[q]){int g=both(C[x.a],U);if(g){nl[q].push_back({(int16_t)g,x.a});G[x.a]=g;H[x.a]=both3(C[x.a],U,Odd);}}
    stable_sort(nl[q].begin(),nl[q].end(),[](const It&x,const It&y){return x.g>y.g;});}
  for(bool ch=true;ch;){ch=false; // apply (C) to all live shifts until nothing changes
    for(int q=0;q<2;q++){List&v=nl[q];size_t o=0;for(const It&x:v){int h=H[x.a];if(lemma(T,r-1,uo-h,ue-(x.g-h)))v[o++]=x;else G[x.a]=-1;}
      if(o<v.size()){v.resize(o);ch=true;}}
    if(ch){for(int q=0;q<2;q++)for(int j=0;j<r;j++)T[q][j+1]=T[q][j]+(j<(int)nl[q].size()?nl[q][j].g:0);if(!lemma(T,r,uo,ue))return false;}}
  int bn=0,bc=1<<30;for(int n=N;n>=2;n--)if(U[n>>6]>>(n&63)&1){int c=0;for(int a:NS[n]){c+=G[a]>0;if(c>=bc)break;}if(c<bc){bc=c;bn=n;}}
  br.clear();for(int a:NS[bn])if(G[a]>0)br.push_back({(int16_t)G[a],(int16_t)a});
  stable_sort(br.begin(),br.end(),[](const It&x,const It&y){return x.g>y.g;});return true;}
void drop(List l[2],int a){List&v=l[a&1];v.erase(find_if(v.begin(),v.end(),[&](const It&x){return x.a==a;}));}
struct Work{vector<int> ch;List nl[33][2],br[33];long long n=0;
  void rec(const Set&U,const List l[2],int r){n++;if(hit)return;if(empty(U)){rep(ch);return;}if(r==0)return;
    if(r==1){int m=both(U,U);for(int q=0;q<2;q++)for(const It&x:l[q]){if(x.g<m)break;if(empty(sub(U,C[x.a]))){ch.push_back(x.a);rep(ch);return;}}return;}
    if(!node(U,l,r,nl[r],br[r]))return;
    for(const It&x:br[r]){drop(nl[r],x.a);ch.push_back(x.a);rec(sub(U,C[x.a]),nl[r],r-1);if(hit)return;ch.pop_back();}}};
int main(int c,char**v){if(c<4)return 2;N=atoi(v[1]);int k=atoi(v[2]),J=atoi(v[3]);if(N<2||N>=LIM||k<1||k>32||J<1)return 2;
  C.assign(N-1,Set{});NS.resize(N+1);St s;s.U=Set{};s.r=k;
  for(int n=2;n<=N;n++){s.U[n>>6]|=1ull<<(n&63);if(n&1)Odd[n>>6]|=1ull<<(n&63);}
  for(int a=0;a<=N-2;a++){s.l[a&1].push_back({(int16_t)LIM,(int16_t)a});for(int n=a+2;n<=N;n++)if(prime(n-a)){C[a][n>>6]|=1ull<<(n&63);NS[n].push_back(a);}}
  vector<St> q{s};while(!hit&&q.size()&&q.size()<20000&&q[0].r>2){vector<St> z;for(St&x:q){total++;if(empty(x.U)){rep(x.ch);break;}List nl[2],br;if(!node(x.U,x.l,x.r,nl,br))continue;
    for(const It&b:br){drop(nl,b.a);z.push_back(St{sub(x.U,C[b.a]),{nl[0],nl[1]},x.r-1,x.ch});z.back().ch.push_back(b.a);}}q.swap(z);}
  atomic<size_t> i{0};vector<thread> T;for(int t=0;t<J;t++)T.emplace_back([&]{Work w;size_t x;while(!hit&&(x=i++)<q.size()){w.ch=q[x].ch;w.rec(q[x].U,q[x].l,q[x].r);if(x%2000==0)fprintf(stderr,"%zu/%zu\n",x,q.size());}total+=w.n;});for(auto&t:T)t.join();
  printf("%s N=%d k=%d nodes=%lld A=",hit?"COVERABLE":"INFEASIBLE",N,k,(long long)total);for(int a:sol)printf("%d ",a);puts("");return hit?1:0;}
