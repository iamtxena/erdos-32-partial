// verify_w N k J [ITER [S s]] : with S,s only first-level subproblems i with i%S==s are searched (exit 3 if none coverable; prints
// the subproblem count and a hash of the subproblem list, so slices can be matched up). Without S:
// exit 0 iff no set of <=k shifts a>=0 covers [2,N] by a+primes; exit 1 if coverable (prints it); 2 usage.
// Written separately from verify_lb*.cpp; uses neither the parity nor the mod-6 lemma. The only bound is
//   WEIGHT BOUND: for any integer weights w_n >= 0, if r shifts cover U then sum_{top r live a} w(C_a n U) >= w(U).
//   EXCLUSION:    if a live a is in such a cover, then w(C_a n U) + sum_{top r-1 others} w(C_b n U) >= w(U).
// Both hold for EVERY w, so the heuristic that picks w cannot affect soundness. Here w_n depends on n mod 30 only.
// Layout: bit n/30 of word n%30 (needs N<=959).
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#if defined(__ARM_NEON) && defined(__ARM_FEATURE_DOTPROD)
#include <arm_neon.h>
#define NEON 1
#endif
using namespace std;
struct alignas(16) Bits{uint32_t w[32];}; struct alignas(16) Cnt{uint8_t c[32];}; struct Wt{float f[30];};
int N,K,ITER=12,SL=1,SI=0; vector<Bits> C; vector<vector<int>> NS; struct Row{uint64_t w[16];}; vector<Row> RS; // RS[n] = bitset of shifts a with n-a prime
 atomic<bool> hit{false}; mutex mu; vector<int> sol;
static inline void count(const Bits&x,const Bits&y,Cnt&o){
#ifdef NEON
  uint16x4_t h[8];for(int i=0;i<8;i++)h[i]=vmovn_u32(vpaddlq_u16(vpaddlq_u8(vcntq_u8(vreinterpretq_u8_u32(vandq_u32(vld1q_u32(x.w+4*i),vld1q_u32(y.w+4*i)))))));
  for(int i=0;i<4;i++)vst1_u8(o.c+8*i,vmovn_u16(vcombine_u16(h[2*i],h[2*i+1])));
#else
  for(int i=0;i<32;i++)o.c[i]=__builtin_popcount(x.w[i]&y.w[i]);
#endif
}
static inline int dot(const Cnt&x,const Cnt&w){
#ifdef NEON
  uint32x4_t s=vdupq_n_u32(0);s=vdotq_u32(s,vld1q_u8(x.c),vld1q_u8(w.c));s=vdotq_u32(s,vld1q_u8(x.c+16),vld1q_u8(w.c+16));return vaddvq_u32(s);
#else
  int s=0;for(int i=0;i<32;i++)s+=x.c[i]*w.c[i];return s;
#endif
}
static inline bool has(const Bits&U,int n){return U.w[n%30]>>(n/30)&1;}
static int size(const Bits&U){int s=0;for(int i=0;i<30;i++)s+=__builtin_popcount(U.w[i]);return s;}
static bool prime(int m){if(m<2)return false;for(int d=2;d*d<=m;d++)if(m%d==0)return false;return true;}
void report(const vector<int>&c){lock_guard<mutex> g(mu);if(!hit){sol=c;hit=true;}}
struct Scr{vector<Cnt> c;vector<int> v;vector<char> in;Scr():c(1024),v(1024),in(1024,0){}};
// Returns false if refuted. L is filtered in place; on success br lists every live shift covering one chosen n of U.
bool node(const Bits&U,vector<int>&L,int r,Wt&w,vector<int>&br){
  static thread_local Scr S; static const Bits all=[]{Bits b;memset(&b,255,sizeof b);return b;}();
  Cnt u;count(U,all,u);u.c[30]=u.c[31]=0;
  size_t m=0;for(int a:L){count(U,C[a],S.c[m]);bool nz=false;uint64_t z[4];memcpy(z,S.c[m].c,32);nz=z[0]|z[1]|z[2]|z[3];if(nz)L[m++]=a;} L.resize(m);
  for(int it=0;it<ITER;it++){
    Cnt q;memset(&q,0,sizeof q);float mx=0;for(int t=0;t<30;t++)if(u.c[t])mx=max(mx,w.f[t]);if(!(mx>0)){for(int t=0;t<30;t++)w.f[t]=1;mx=1;}
    for(int t=0;t<30;t++)q.c[t]=(uint8_t)min(255.f,w.f[t]*(255.f/mx));
    int need=dot(u,q),top[34],id[34];for(int i=0;i<=r;i++){top[i]=0;id[i]=-1;}
    for(size_t i=0;i<m;i++){int g=S.v[i]=dot(S.c[i],q);if(g>top[r-1]){int j=r-1;while(j>0&&top[j-1]<g){top[j]=top[j-1];id[j]=id[j-1];j--;}top[j]=g;id[j]=(int)i;}}
    int s1=0;for(int i=0;i<r-1;i++)s1+=top[i]; int s=s1+top[r-1];
    if(s<need)return false;
    // subgradient step on classes, from the current top r
    int x[30]={0};for(int i=0;i<r;i++)if(id[i]>=0)for(int t=0;t<30;t++)x[t]+=S.c[id[i]].c[t];
    float eta=1.2f/(1+0.35f*it);for(int t=0;t<30;t++)if(u.c[t]){float d=(float)(u.c[t]-x[t])/(u.c[t]+2);d=max(-1.f,min(1.f,d));w.f[t]=max(w.f[t]/mx,0.004f)*expf(eta*d);}else w.f[t]=w.f[t]/mx;
    // exclusion: s1 = top r-1 sum over all live shifts, an upper bound for the r-1 others
    int cut=need-s1;if(cut>0){size_t o=0;for(size_t i=0;i<m;i++)if(S.v[i]>=cut){L[o]=L[i];S.c[o]=S.c[i];S.v[o]=S.v[i];o++;}m=o;L.resize(m);}
  }
  for(size_t i=0;i<m;i++)S.in[L[i]]=1;
  uint64_t lv[16]={0};for(size_t i=0;i<m;i++)lv[L[i]>>6]|=1ull<<(L[i]&63);
  int bn=0,bc=1<<30;for(int n=2;n<=N&&bc;n++)if(has(U,n)){int c=0,e=(n-2)>>6;const uint64_t*R=RS[n].w;for(int i=0;i<=e;i++)c+=__builtin_popcountll(R[i]&lv[i]);if(c<bc){bc=c;bn=n;}}
  br.clear();for(int a:NS[bn])if(S.in[a])br.push_back(a);
  vector<pair<int,int>>& z=*[]{static thread_local vector<pair<int,int>> z;return &z;}();z.clear();
  for(size_t i=0;i<m;i++){int a=L[i];if(a<bn&&prime(bn-a))z.push_back({-S.v[i],a});S.in[a]=0;}
  sort(z.begin(),z.end());if(z.size()!=br.size())abort();for(size_t i=0;i<z.size();i++)br[i]=z[i].second;
  return true;}
static Bits minus_(const Bits&U,int a){Bits r;for(int i=0;i<32;i++)r.w[i]=U.w[i]&~C[a].w[i];return r;}
struct Work{vector<int> L[33],br[33],ch;long long n[33]={};
  void rec(const Bits&U,const vector<int>&P,int r,Wt w){n[r]++;if(hit)return;if(!size(U)){report(ch);return;}if(!r)return;
    if(r==1){for(int a:P)if(!size(minus_(U,a))){ch.push_back(a);report(ch);return;}return;}
    L[r]=P;if(!node(U,L[r],r,w,br[r]))return;
    for(int a:br[r]){L[r].erase(find(L[r].begin(),L[r].end(),a));ch.push_back(a);rec(minus_(U,a),L[r],r-1,w);if(hit)return;ch.pop_back();}}};
struct St{Bits U;vector<int> L,ch;Wt w;};
int main(int c,char**v){if(c<4)return 2;N=atoi(v[1]);K=atoi(v[2]);int J=atoi(v[3]);if(c>4)ITER=atoi(v[4]);if(c==7){SL=atoi(v[5]);SI=atoi(v[6]);}else if(c>5)return 2;if(SL<1||SI<0||SI>=SL)return 2;if(N<2||N>959||K<1||K>32||J<1||ITER<1)return 2;
  C.resize(N-1);NS.resize(N+1);RS.assign(N+1,Row{});St s;memset(&s.U,0,sizeof s.U);for(int n=2;n<=N;n++)s.U.w[n%30]|=1u<<(n/30);for(auto&f:s.w.f)f=1;
  for(int a=0;a<=N-2;a++){s.L.push_back(a);memset(&C[a],0,sizeof(Bits));for(int n=a+2;n<=N;n++)if(prime(n-a)){NS[n].push_back(a);RS[n].w[a>>6]|=1ull<<(a&63);C[a].w[n%30]|=1u<<(n/30);}}
  vector<St> q{s};int r=K;long long tot=0;
  while(!hit&&q.size()&&q.size()<20000&&r>2){vector<St> z;for(St&x:q){tot++;if(!size(x.U)){report(x.ch);break;}vector<int> br;if(!node(x.U,x.L,r,x.w,br))continue;
      for(int a:br){x.L.erase(find(x.L.begin(),x.L.end(),a));z.push_back(St{minus_(x.U,a),x.L,x.ch,x.w});z.back().ch.push_back(a);}}q.swap(z);r--;}
  uint64_t H=1469598103934665603ull;auto mix=[&](uint64_t z){H=(H^z)*1099511628211ull;};for(St&x:q){for(int a:x.ch)mix(a);mix(1u<<20);for(int a:x.L)mix(a);mix(1u<<21);}
  atomic<size_t> i{(size_t)SI};atomic<long long> done{0};vector<thread> T;for(int t=0;t<J;t++)T.emplace_back([&]{Work w;size_t x;while(!hit&&(x=i.fetch_add(SL))<q.size()){w.ch=q[x].ch;w.rec(q[x].U,q[x].L,r,q[x].w);if(x%1000==0)fprintf(stderr,"%zu/%zu\n",x,q.size());}long long s=0;for(auto y:w.n)s+=y;done+=s;});for(auto&t:T)t.join();
  tot+=done;printf("%s nodes=%lld",hit?"COVERABLE":SL>1?"SLICE_INFEASIBLE":"INFEASIBLE",tot);if(hit){sort(sol.begin(),sol.end());printf(" A=");for(int a:sol)printf("%d ",a);}printf(" slice=%d/%d subproblems=%zu hash=%016llx\n",SI,SL,q.size(),(unsigned long long)H);return hit?1:SL>1?3:0;}
