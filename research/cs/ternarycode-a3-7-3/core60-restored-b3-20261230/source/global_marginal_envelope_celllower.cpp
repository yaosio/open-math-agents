// Exact relaxation: for each pair of one-coordinate frequency types,
// enumerate all 3x3 marginal tables with the published shortening caps.
// Then enumerate sorted 7-type multisets to bound B2 conditional on B1.
#include<bits/stdc++.h>
using namespace std;
using T=array<int,3>;vector<T>V;vector<int>M;int mn[64][64],mx[64][64];long long tables=0,typemult=0;int lowc=26,highc=38,mixed=54;map<int,pair<int,int>> env;
vector<T> rows(int r,T c){vector<T>v;int u[3],l[3];for(int j=0;j<3;j++){u[j]=min(18,r+c[j]-(100-mixed));l[j]=max({0,r-33,c[j]-33});}for(int a=l[0];a<=u[0];a++)for(int b=l[1];b<=u[1];b++){int z=r-a-b;if(z>=l[2]&&z<=u[2])v.push_back({a,b,z});}return v;}
int sq(T x){return x[0]*x[0]+x[1]*x[1]+x[2]*x[2];}
void rec(int last,int depth,int s1,int l,int h,vector<int>&P){
 if(depth==7){typemult++;auto it=env.find(s1);if(it==env.end())env[s1]={l,h};else it->second={min(it->second.first,l),max(it->second.second,h)};return;}
 for(int i=last;i<(int)V.size();i++){int a=l,b=h;bool good=true;for(int j:P){if(mx[i][j]<0){good=false;break;}a+=mn[i][j];b+=mx[i][j];}if(!good)continue;P.push_back(i);rec(i,depth+1,s1+M[i],a,b,P);P.pop_back();}
}
int main(int ac,char**av){if(ac>1)mixed=atoi(av[1]);if(ac>2)lowc=atoi(av[2]);if(ac>3)highc=atoi(av[3]);for(int a=lowc;a<=highc;a++)for(int b=a;b<=highc;b++){int c=100-a-b;if(c>=b&&c<=highc){V.push_back({a,b,c});M.push_back(a*a+b*b+c*c);}}assert(V.size()<=64);
 for(int i=0;i<(int)V.size();i++)for(int j=i;j<(int)V.size();j++){T r=V[i],c=V[j];int lo=1e9,hi=-1;auto A=rows(r[0],c),B=rows(r[1],c);for(T a:A)for(T b:B){T z;bool ok=true;for(int k=0;k<3;k++){z[k]=c[k]-a[k]-b[k];if(z[k]<max({0,r[2]-33,c[k]-33})||z[k]>min(18,r[2]+c[k]-(100-mixed)))ok=false;}if(ok){tables++;int q=sq(a)+sq(b)+sq(z);lo=min(lo,q);hi=max(hi,q);}}mn[i][j]=mn[j][i]=lo;mx[i][j]=mx[j][i]=hi;}
 for(int i=0;i<(int)V.size();i++)cout<<"type "<<i<<" "<<V[i][0]<<" "<<V[i][1]<<" "<<V[i][2]<<" "<<M[i]<<"\n";for(int i=0;i<(int)V.size();i++)for(int j=i;j<(int)V.size();j++)cout<<"pair "<<i<<" "<<j<<" "<<mn[i][j]<<" "<<mx[i][j]<<"\n";
 vector<int>P;rec(0,0,0,0,0,P);for(auto [s,b]:env){assert((s-700)%2==0&&(b.first-2100)%2==0&&(b.second-2100)%2==0);cout<<"bound "<<(s-700)/2<<" "<<(b.first-2100)/2<<" "<<(b.second-2100)/2<<"\n";}
 cerr<<"types "<<V.size()<<" tables "<<tables<<" multisets "<<typemult<<" reachable B1 "<<env.size()<<"\n";
}
