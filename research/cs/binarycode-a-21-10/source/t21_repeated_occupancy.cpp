// Necessary h=B^T s projection constraints for repeated agreement coordinates.
// c_j occupancy, a_j active pair count. Orient h by singleton sign.
// h_j=(22-c_j-paritygroup_size)/2 + signed z-degree.
// sum h=2T, |h_j|<=T-a_j, h_j≡T-a_j mod2.
// sum h²>=T(20-T)+sum a_j² and <=T(20+T)-sum a_j².
// L1 budget on signed z-degree from L=sum(2z²-z), sum e=T-O(21-O)/2.
#include <bits/stdc++.h>
using namespace std;struct Ty{int c,a,w;};vector<Ty>types,cur;int wantO;long long nodes,agg,pass,cheapfail;ofstream out;
int C(int n,int k){if(k<0||n<k)return 0;int r=1;for(int i=1;i<=k;i++)r=r*(n-i+1)/i;return r;}
bool aggregate(int O,int T,int W){int L=21-W/2,S=336-W/2;if(abs(4*T-2*O*(21-O))>4*L)return false;int B=INT_MAX;for(int q=S%2;q<=min(21,336-S);q+=2)B=min(B,C(21-q,3)+C(q,2)*(21-q));int p1=231-W/2,val=39130+72*p1-1880*21;if(val<1330+8*max(0,B-19*L))return false;return true;}
bool check(int T,int W){agg++;int L=21-W/2,D=T-wantO*(21-wantO)/2;if(abs(D)>L)return false;int P=L+D,N=L-D; // max total positive and negative incident correction
 vector<Ty>v=cur;while(v.size()<21)v.push_back({0,0,0});int sumA2=0;vector<vector<array<int,3>>>opts;int minP=0,minN=0,maxH=0;
 for(auto x:v){sumA2+=x.a*x.a;int g=x.c%2?wantO:21-wantO,b=(22-x.c-g)/2,lim=T-x.a;vector<array<int,3>>o;int mp=INT_MAX,mn=INT_MAX,mh=-1;for(int h=-lim;h<=lim;h+=2){int p=max(h-b,0),n=max(b-h,0);if(p>P||n>N)continue;o.push_back({p,n,h*h});mp=min(mp,p);mn=min(mn,n);mh=max(mh,h*h);}if(o.empty())return false;minP+=mp;minN+=mn;maxH+=mh;opts.push_back(o);}
 int need=T*(20-T)+sumA2,hi=T*(20+T)-sumA2;if(minP>P||minN>N||maxH<need){cheapfail++;return false;}
 sort(opts.begin(),opts.end(),[](auto&a,auto&b){return a.size()<b.size();});int cols=N+1,nn=(P+1)*cols;vector<int> mx(nn,-1),mn(nn,INT_MAX),mx2(nn),mn2(nn);mx[0]=mn[0]=0;
 for(auto&o:opts){fill(mx2.begin(),mx2.end(),-1);fill(mn2.begin(),mn2.end(),INT_MAX);for(int p=0;p<=P;p++)for(int n=0;n<=N;n++){int i=p*cols+n;if(mx[i]<0)continue;for(auto [u,w,h]:o)if(p+u<=P&&n+w<=N){int j=(p+u)*cols+n+w;mx2[j]=max(mx2[j],mx[i]+h);mn2[j]=min(mn2[j],mn[i]+h);}}mx.swap(mx2);mn.swap(mn2);}
 for(int p=0;p<=P;p++){int n=p-2*D;if(n<0||n>N)continue;int i=p*cols+n;if(mx[i]>=need&&mn[i]<=hi)return true;}return false;}
void dfs(int start,int c,int o,int T,int W){nodes++;if(c==21){if(o!=wantO||!aggregate(o,T,W))return;if(check(T,W)){pass++;out<<wantO<<" "<<T<<" "<<W;for(auto x:cur)out<<" "<<x.c<<":"<<x.a;out<<"\n";}return;}for(int k=start;k<(int)types.size();k++){auto x=types[k];if(c+x.c>21)break;if(W+x.w>42||o+x.c%2>wantO||o+x.c%2+21-c-x.c<wantO)continue;cur.push_back(x);dfs(k,c+x.c,o+x.c%2,T+x.a,W+x.w);cur.pop_back();}}
int main(int argc,char**argv){wantO=atoi(argv[1]);out.open(argv[2]);for(int c=1;c<=21;c++)for(int a=0;a<=c;a++){int v=c-2*a,w=v*(v+1);if(w<=42)types.push_back({c,a,w});}auto st=chrono::steady_clock::now();dfs(0,0,0,0,0);cout<<"O "<<wantO<<" nodes "<<nodes<<" aggregate "<<agg<<" cheapfail "<<cheapfail<<" pass "<<pass<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
