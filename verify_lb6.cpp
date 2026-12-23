// verify_lb6 N k J [R6] : exit 0 iff no set of <=k shifts a>=0 covers [2,N] by a+primes; exit 1 if coverable (prints it); 2 usage.
// Exhaustion with the mod-6 lemma (SUBMISSION_DRAFT.md). For a = c mod 6 the primes p>=5 send a only to classes c+1, c-1
// mod 6; p=2,3 give the single points a+2 (class c+2), a+3 (class c+3).
// Per live shift: g1=|U_{c+1} n (a+P5)|, g2=|U_{c-1} n (a+P5)|, s=g1+g2+[a+3 in U] (everything of parity opposite to a).
// Let n_c = number of remaining shifts in class c (sum r), and K1,K2,KS[c][j] the sums of the j largest g1,g2,s in class c.
//   |U_t| <= K1[t-1][n_{t-1}] + K2[t+1][n_{t+1}] + n_{t-2} + n_{t-3}                       for each class t      (six conditions)
//   |U_q'| <= sum_{c=q mod 2} KS[c][n_c] + sum_{c=q' mod 2} n_c                            q' = 1-q            (two conditions)
// A state with no admissible (n_c) is dead. A shift a of class c is excluded from the subtree if for every admissible (n_c)
// with n_c>=1, replacing one top term of class c by a's own g1,g2,s breaks a condition. Used for r<=R6 (default 8); for
// larger r only the parity form (two conditions, n_even+n_odd=r) is used. Branching: some live shift covers a chosen n.
#include <array>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#ifdef __ARM_NEON
#include <arm_neon.h>
#endif
using namespace std; typedef uint64_t u64;
constexpr int W=3, LIM=6*64*W; typedef array<u64,W> Cl; struct Set{Cl c[6];};
int N,R6=8; vector<array<Cl,2>> Bk; vector<vector<int>> NS; atomic<bool> hit{false}; mutex mu; vector<int> sol; atomic<long long> by[33];
static inline int cnt(const Cl&a){int s=0;for(int i=0;i<W;i++)s+=__builtin_popcountll(a[i]);return s;}
static inline int cnt(const Cl&a,const Cl&b){int s=0;for(int i=0;i<W;i++)s+=__builtin_popcountll(a[i]&b[i]);return s;}
// p=|x n A|, q=|y n B|
static inline void two(const array<Cl,2>&m,const Cl&A,const Cl&B,int&p,int&q){
#ifdef __ARM_NEON
  auto ld=[](const u64*z){return vld1q_u64(z);};
  uint8x16_t a=vcntq_u8(vreinterpretq_u8_u64(vandq_u64(ld(&m[0][0]),ld(&A[0])))),b=vcntq_u8(vreinterpretq_u8_u64(vandq_u64(ld(&m[1][0]),ld(&B[0]))));
  uint8x16_t c=vcntq_u8(vreinterpretq_u8_u64(vandq_u64(vcombine_u64(vld1_u64(&m[0][2]),vld1_u64(&m[1][2])),vcombine_u64(vld1_u64(&A[2]),vld1_u64(&B[2])))));
  uint8x8_t lo=vadd_u8(vadd_u8(vget_low_u8(a),vget_high_u8(a)),vget_low_u8(c)),hi=vadd_u8(vadd_u8(vget_low_u8(b),vget_high_u8(b)),vget_high_u8(c));
  p=vaddv_u8(lo);q=vaddv_u8(hi); // each <= 192, no overflow
#else
  p=cnt(m[0],A);q=cnt(m[1],B);
#endif
}
static inline int has(const Set&U,int n){int i=n/6;return U.c[n%6][i>>6]>>(i&63)&1;}
static inline void clr(Set&U,int n){int i=n/6;U.c[n%6][i>>6]&=~(1ull<<(i&63));}
static inline int up(int c){return c==5?0:c+1;} static inline int dn(int c){return c==0?5:c-1;}
static inline int pt3(const Set&U,int a){return a+3<=N&&has(U,a+3);}
static inline Set sub(const Set&U,int a){Set r=U;int c=a%6;Cl&x=r.c[up(c)],&y=r.c[dn(c)];for(int i=0;i<W;i++){x[i]&=~Bk[a][0][i];y[i]&=~Bk[a][1][i];}clr(r,a+2);if(a+3<=N)clr(r,a+3);return r;}
struct It{int16_t g,a;}; typedef vector<It> List; struct Live{List l[6];}; // sorted by g descending, g >= true total gain
struct Dist{int8_t n[6];}; vector<Dist> D[33];
bool prime(int m){if(m<2)return false;for(int d=2;d*d<=m;d++)if(m%d==0)return false;return true;}
void report(const vector<int>&c){lock_guard<mutex> g(mu);if(!hit){sol=c;hit=true;}}
static inline void ins(int*t,int r,int g){if(g>t[r-1]){int i=r-1;while(i>0&&t[i-1]<g){t[i]=t[i-1];i--;}t[i]=g;}}
struct Need{int a,b,s;};
struct Scr{int16_t g1[LIM],g2[LIM],s[LIM],G[LIM];int c[LIM+1];List tmp;vector<Need> nd[6];Scr(){fill(G,G+LIM,-1);}};
bool par(const int T[2][33],int r,int uo,int ue){ // parity form: T[q] top sums of s over shifts of parity q; +1 per opposite shift
  for(int j=0;j<=r;j++)if(T[0][j]+r-j>=uo&&T[1][r-j]+j>=ue)return true;return false;}
bool node(const Set&U,const Live&L,int r,Live&nl,List&br){
  int u[6];for(int c=0;c<6;c++)u[c]=cnt(U.c[c]);int uo=u[1]+u[3]+u[5],ue=u[0]+u[2]+u[4],T[2][33];
  for(int q=0;q<2;q++){int t[33]={0};for(int c=q;c<6;c+=2)for(const It&x:L.l[c]){if(x.g<=t[r-1])break;
      int p,q2;two(Bk[x.a],U.c[up(c)],U.c[dn(c)],p,q2);ins(t,r,p+q2+pt3(U,x.a));}
    T[q][0]=0;for(int j=0;j<r;j++)T[q][j+1]=T[q][j]+t[j];}
  if(!par(T,r,uo,ue))return false;
  static thread_local Scr S;
  int tp[6][3][33]={};for(int c=0;c<6;c++){const Cl&A=U.c[up(c)],&B=U.c[dn(c)];
    auto&t=tp[c];auto&v=nl.l[c];v.clear();
    for(const It&x:L.l[c]){int a=x.a,p,q;two(Bk[a],A,B,p,q);int s=p+q+pt3(U,a),g=s+has(U,a+2);if(g){S.g1[a]=p;S.g2[a]=q;S.s[a]=s;v.push_back({(int16_t)g,x.a});ins(t[0],r,p);ins(t[1],r,q);ins(t[2],r,s);}}}
  const bool six=r<=R6;
  for(bool ch=true,first=true;ch;first=false){ch=false; int K[6][3][33];
    for(int c=0;c<6;c++){auto&t=tp[c];if(!first){for(auto&y:t)fill(y,y+r,0);for(const It&x:nl.l[c]){ins(t[0],r,S.g1[x.a]);ins(t[1],r,S.g2[x.a]);ins(t[2],r,S.s[x.a]);}}
      for(int k=0;k<3;k++){K[c][k][0]=0;for(int j=0;j<r;j++)K[c][k][j+1]=K[c][k][j]+t[k][j];}}
    for(int c=0;c<6;c++)S.nd[c].clear();
    if(six){ for(const Dist&d:D[r]){const int8_t*n=d.n;int sl[6];bool ok=true;
        for(int t=0;t<6&&ok;t++){sl[t]=K[dn(t)][0][n[dn(t)]]+K[up(t)][1][n[up(t)]]+n[(t+4)%6]+n[(t+3)%6]-u[t];ok=sl[t]>=0;}
        if(!ok)continue;int ne=n[0]+n[2]+n[4],so=K[0][2][n[0]]+K[2][2][n[2]]+K[4][2][n[4]]+r-ne-uo,se=K[1][2][n[1]]+K[3][2][n[3]]+K[5][2][n[5]]+ne-ue;
        if(so<0||se<0)continue;
        for(int c=0;c<6;c++)if(n[c]){int j=n[c];S.nd[c].push_back({K[c][0][j]-K[c][0][j-1]-sl[up(c)],K[c][1][j]-K[c][1][j-1]-sl[dn(c)],K[c][2][j]-K[c][2][j-1]-(c&1?se:so)});}}
    } else { for(int q=0;q<2;q++){int t[33]={0};for(int c=q;c<6;c+=2)for(const It&x:nl.l[c])ins(t,r,S.s[x.a]);for(int j=0;j<r;j++)T[q][j+1]=T[q][j]+t[j];}
      for(int j=0;j<=r;j++){int so=T[0][j]+r-j-uo,se=T[1][r-j]+j-ue;if(so<0||se<0)continue;
        if(j)for(int c=0;c<6;c+=2)S.nd[c].push_back({0,0,T[0][j]-T[0][j-1]-so}); if(j<r)for(int c=1;c<6;c+=2)S.nd[c].push_back({0,0,T[1][r-j]-T[1][r-j-1]-se});}}
    bool any=false;
    for(int c=0;c<6;c++){auto&nd=S.nd[c];List&v=nl.l[c]; any|=!nd.empty();
      size_t m=0;for(const Need&x:nd){bool dom=false;for(size_t i=0;i<m&&!dom;i++)dom=nd[i].a<=x.a&&nd[i].b<=x.b&&nd[i].s<=x.s;if(!dom)nd[m++]=x;}
      size_t o=0;for(const It&x:v){int p=S.g1[x.a],q=S.g2[x.a],s=S.s[x.a];for(size_t i=0;i<m;i++)if(p>=nd[i].a&&q>=nd[i].b&&s>=nd[i].s){v[o++]=x;break;}}
      if(o<v.size()){v.resize(o);ch=true;}}
    if(!any)return false;}
  for(int c=0;c<6;c++){auto&tmp=S.tmp;tmp.swap(nl.l[c]);int mx=0;for(const It&x:tmp)mx=max(mx,(int)x.g); // counting sort by gain, descending, stable
    fill(S.c,S.c+mx+2,0);for(const It&x:tmp)S.c[x.g]++;int at=0;for(int g=mx;g>0;g--){int z=S.c[g];S.c[g]=at;at+=z;}
    nl.l[c].resize(tmp.size());for(const It&x:tmp)nl.l[c][S.c[x.g]++]=x;}
  for(int c=0;c<6;c++)for(const It&x:nl.l[c])S.G[x.a]=x.g;
  int bn=0,bc=1<<30;for(int n=N;n>=2&&bc;n--)if(has(U,n)){int c=0;for(int a:NS[n]){c+=S.G[a]>0;if(c>=bc)break;}if(c<bc){bc=c;bn=n;}}
  br.clear();for(int a:NS[bn])if(S.G[a]>0)br.push_back({S.G[a],(int16_t)a});
  for(int c=0;c<6;c++)for(const It&x:nl.l[c])S.G[x.a]=-1;
  stable_sort(br.begin(),br.end(),[](const It&x,const It&y){return x.g>y.g;});return true;}
void drop(Live&L,int a){List&v=L.l[a%6];v.erase(find_if(v.begin(),v.end(),[&](const It&x){return x.a==a;}));}
int size(const Set&U){int s=0;for(int c=0;c<6;c++)s+=cnt(U.c[c]);return s;}
struct Work{Live nl[33];List br[33];vector<int> ch;long long n[33]={};
  void rec(const Set&U,const Live&L,int r){n[r]++;if(hit)return;int m=size(U);if(!m){report(ch);return;}if(r==0)return;
    if(r==1){for(int c=0;c<6;c++)for(const It&x:L.l[c]){if(x.g<m)break;if(!size(sub(U,x.a))){ch.push_back(x.a);report(ch);return;}}return;}
    if(!node(U,L,r,nl[r],br[r]))return;
    for(const It&x:br[r]){drop(nl[r],x.a);ch.push_back(x.a);rec(sub(U,x.a),nl[r],r-1);if(hit)return;ch.pop_back();}}};
struct St{Set U;Live L;int r;vector<int> ch;};
int main(int c,char**v){if(c<4)return 2;N=atoi(v[1]);int k=atoi(v[2]),J=atoi(v[3]);if(c>4)R6=atoi(v[4]);if(N<2||N>=LIM||k<1||k>32||J<1||R6>12)return 2;
  for(int r=1;r<=R6;r++){Dist d;for(int a=0;a<=r;a++)for(int b=0;a+b<=r;b++)for(int e=0;a+b+e<=r;e++)for(int f=0;a+b+e+f<=r;f++)for(int g=0;a+b+e+f+g<=r;g++){d.n[0]=a;d.n[1]=b;d.n[2]=e;d.n[3]=f;d.n[4]=g;d.n[5]=r-a-b-e-f-g;D[r].push_back(d);}}
  Bk.assign(N-1,{});NS.resize(N+1);St s;s.U=Set{};s.r=k;for(int n=2;n<=N;n++)s.U.c[n%6][(n/6)>>6]|=1ull<<((n/6)&63);
  for(int a=0;a<=N-2;a++){s.L.l[a%6].push_back({(int16_t)LIM,(int16_t)a});for(int n=a+2;n<=N;n++)if(prime(n-a)){NS[n].push_back(a);int p=n-a,i=n/6;if(p>3)Bk[a][p%6==1?0:1][i>>6]|=1ull<<(i&63);}}
  vector<St> q{s};while(!hit&&q.size()&&q.size()<20000&&q[0].r>2){vector<St> z;for(St&x:q){by[x.r]++;if(!size(x.U)){report(x.ch);break;}Live nl;List br;if(!node(x.U,x.L,x.r,nl,br))continue;
    for(const It&b:br){drop(nl,b.a);z.push_back(St{sub(x.U,b.a),nl,x.r-1,x.ch});z.back().ch.push_back(b.a);}}q.swap(z);}
  atomic<size_t> i{0};vector<thread> T;for(int t=0;t<J;t++)T.emplace_back([&]{Work w;size_t x;while(!hit&&(x=i++)<q.size()){w.ch=q[x].ch;w.rec(q[x].U,q[x].L,q[x].r);if(x%2000==0)fprintf(stderr,"%zu/%zu\n",x,q.size());}for(int r=0;r<33;r++)by[r]+=w.n[r];});for(auto&t:T)t.join();
  long long tot=0;for(int r=0;r<33;r++)tot+=by[r];printf("%s nodes=%lld",hit?"COVERABLE":"INFEASIBLE",tot);if(hit){sort(sol.begin(),sol.end());printf(" A=");for(int a:sol)printf("%d ",a);}
  printf(" by_r:");for(int r=0;r<=k;r++)printf(" %lld",(long long)by[r]);puts("");return hit?1:0;}
