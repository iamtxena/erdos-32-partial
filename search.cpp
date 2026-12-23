// Exact search for M_v(k)=max N s.t. some A subset Z_{>=v}, |A|<=k, has every n in [v+2,N] equal to p+a.
// usage: search v k N0 [threads] ; feasibility tests from N0 upward until infeasible.
#include <vector>
#include <deque>
#include <algorithm>
#include <mutex>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <atomic>
using namespace std; typedef unsigned long long u64;
#ifndef WW
#define WW 16
#endif
const int W=WW, MX=64*W; struct B{u64 w[W]={0};};
static inline int gain(const B&a,const B&u){int s=0;for(int i=0;i<W;i++)s+=__builtin_popcountll(a.w[i]&u.w[i]);return s;}
int v,N; vector<B> C; vector<vector<int>> cand; B par[2];
atomic<bool> found; vector<int> sol; mutex mu; atomic<u64> nodes;
struct S{ B U; vector<char> ban; vector<int> ch; u64 nd=0;
 // expand: returns false if pruned; fills branch list ordered by gain
 bool expand(int r,vector<int>&br,int g[]){
  int u[2]; for(int q=0;q<2;q++)u[q]=gain(par[q],U);
  // class q: a with a==q mod 2 covers parity 1-q by odd primes, and only a+2 in parity q
  static thread_local int cnt[2][MX+1]; int mx[2]={0,0};
  memset(cnt,0,sizeof cnt);
  for(int a=v;a<=N-2;a++){ if(ban[a]){g[a]=0;continue;} g[a]=gain(C[a],U); int q=a&1; cnt[q][g[a]]++; mx[q]=max(mx[q],g[a]); }
  // prefix sums of top gains per class
  int pre[2][64]; for(int q=0;q<2;q++){int j=0,s=0;pre[q][0]=0;for(int x=mx[q];x>0&&j<r;x--)for(int c=cnt[q][x];c>0&&j<r;c--){s+=x;pre[q][++j]=s;} while(j<r)pre[q][++j]=s;}
  bool ok=false; for(int j=0;j<=r&&!ok;j++) // j even a's, r-j odd a's
    ok = pre[0][j]+(r-j)>=u[1] && pre[1][r-j]+j>=u[0] && pre[0][j]+pre[1][r-j]>=u[0]+u[1];
  if(!ok)return false;
  // branch on uncovered n with fewest live candidates
  int bn=-1,bc=1e9; for(int i=0;i<W;i++){u64 x=U.w[i];while(x){int n=i*64+__builtin_ctzll(x);x&=x-1;int c=0;for(int a:cand[n])c+=!ban[a];if(c<bc){bc=c;bn=n;}}}
  br.clear(); for(int a:cand[bn])if(!ban[a])br.push_back(a);
  sort(br.begin(),br.end(),[&](int x,int y){return g[x]!=g[y]?g[x]>g[y]:x<y;}); return true; }
 bool empty(){for(int i=0;i<W;i++)if(U.w[i])return false;return true;}
 void rep(){lock_guard<mutex>l(mu);if(!found){found=true;sol=ch;}}
 void dfs(int r){ nd++; if(found)return; if(empty()){rep();return;} if(!r)return;
  if(r==1){ for(int a=v;a<=N-2;a++)if(!ban[a]){bool f=true;for(int i=0;i<W&&f;i++)f=!(U.w[i]&~C[a].w[i]);if(f){ch.push_back(a);rep();return;}} return;}
  vector<int> br;int g[MX+1]; if(!expand(r,br,g))return; B sv=U; 
  for(int a:br){ for(int i=0;i<W;i++)U.w[i]=sv.w[i]&~C[a].w[i]; ch.push_back(a); dfs(r-1); ch.pop_back(); U=sv; ban[a]=1; if(found)break; }
  for(int a:br)ban[a]=0; }
};
struct Job{S s;int r;};
bool feasible(int k,int T){ if(N>=MX){puts("N exceeds bitset");exit(3);} C.assign(N+1,B());cand.assign(N+1,{});par[0]=par[1]=B();
 vector<char> P(N+1,1);P[0]=0;P[1]=0;for(int i=2;i<=N;i++)for(int j=2*i;j<=N;j+=i)P[j]=0;
 S s;s.ban.assign(N+1,0);
 for(int n=v+2;n<=N;n++){s.U.w[n/64]|=1ull<<(n%64);par[n&1].w[n/64]|=1ull<<(n%64);for(int a=v;a<=n-2;a++)if(P[n-a]){C[a].w[n/64]|=1ull<<(n%64);cand[n].push_back(a);}}
 found=false;sol.clear();nodes=0; deque<Job> q;q.push_back({s,k});
 while(!q.empty()&&q.size()<4000&&!found){Job j=q.front();q.pop_front(); if(j.s.empty()){j.s.rep();break;} if(j.r<=2){q.push_back(j);break;}
  vector<int>br;int g[MX+1]; if(!j.s.expand(j.r,br,g))continue; S t=j.s; for(int a:br){S c=t;for(int i=0;i<W;i++)c.U.w[i]&=~C[a].w[i];c.ch.push_back(a);q.push_back({c,j.r-1});t.ban[a]=1;}}
 atomic<size_t> ix{0};vector<thread>th;for(int t=0;t<T;t++)th.emplace_back([&]{for(;;){size_t i=ix++;if(i>=q.size()||found)break;q[i].s.dfs(q[i].r);nodes+=q[i].s.nd;}});
 for(auto&t:th)t.join(); return found;}
int main(int c,char**a){v=atoi(a[1]);int k=atoi(a[2]);N=atoi(a[3]);int T=c>4?atoi(a[4]):1;
 for(;;N++){auto t0=chrono::steady_clock::now();bool f=feasible(k,T);double s=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  if(!f){printf("v=%d k=%d N=%d INFEASIBLE nodes=%llu t=%.2f\n",v,k,N,(u64)nodes,s);fflush(stdout);return 0;}
  // extend N to actual reach of the witness
  auto isp=[](int m){if(m<2)return false;for(int d=2;d*d<=m;d++)if(m%d==0)return false;return true;};
  sort(sol.begin(),sol.end());int n=N;for(;;){bool g=false;for(int x:sol)g|=isp(n+1-x);if(!g)break;n++;} N=n;
  printf("v=%d k=%d N=%d FEASIBLE t=%.2f A=",v,k,N,s);for(int x:sol)printf("%d ",x);puts("");fflush(stdout);}}
