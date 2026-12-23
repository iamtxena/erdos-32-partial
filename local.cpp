// tabu/weighting local search: local k N0 seconds seed -> witnesses, raising N as found (heuristic; only yields witnesses)
#include <vector>
#include <random>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using namespace std;
int main(int c,char**v){int k=atoi(v[1]),N=atoi(v[2]);double lim=atof(v[3]);mt19937 R(atoi(v[4]));
 vector<char>P(4000,1);P[0]=P[1]=0;for(int i=2;i<4000;i++)for(int j=2*i;j<4000;j+=i)P[j]=0;
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 while(el()<lim){ int m=N-1; vector<int>A{0};while((int)A.size()<k){int a=R()%(N/2);if(find(A.begin(),A.end(),a)==A.end())A.push_back(a);}
  vector<int>w(N+1,1),cv(N+1,0);vector<long>tabu(m,0);for(int a:A)for(int n=a+2;n<=N;n++)cv[n]+=P[n-a];
  for(long it=1;it<60000&&el()<lim;it++){ vector<int>un;for(int n=2;n<=N;n++)if(!cv[n])un.push_back(n);
   if(un.empty()){sort(A.begin(),A.end());int n=N;for(;;){bool g=0;for(int a:A)g|=P[n+1-a];if(!g)break;n++;}printf("k=%d N=%d A=",k,n);for(int a:A)printf("%d ",a);puts("");fflush(stdout);N=n+1;break;}
   int bi=-1;long bl=1e18;for(int i=0;i<k;i++){if(A[i]==0)continue;long l=0;for(int n=A[i]+2;n<=N;n++)if(P[n-A[i]]&&cv[n]==1)l+=w[n];if(l<bl||(l==bl&&R()%2)){bl=l;bi=i;}}
   if(R()%50==0)do bi=R()%k;while(A[bi]==0);
   int o=A[bi];for(int n=o+2;n<=N;n++)cv[n]-=P[n-o];
   int t=un[R()%un.size()],ba=-1;long bg=-1;for(int a=0;a<=t-2;a++)if(P[t-a]&&a!=o&&tabu[a]<it&&find(A.begin(),A.end(),a)==A.end()){long g=0;for(int n=a+2;n<=N;n++)if(P[n-a]&&!cv[n])g+=w[n];if(g>bg||(g==bg&&R()%2)){bg=g;ba=a;}}
   if(ba<0)ba=o; A[bi]=ba;tabu[o]=it+5+R()%10;for(int n=ba+2;n<=N;n++)cv[n]+=P[n-ba];
   for(int n=2;n<=N;n++)if(!cv[n])w[n]++; } } }
