// For each pair-coordinate table, bound its refinements into 3-coordinate
// cells using exact perfect-completion and mixed shortening caps. Aggregate
// via 7 marginal types. A B1-dependent linear envelope in B2/B3.
#include<bits/stdc++.h>
using namespace std;using T=array<int,3>;constexpr int K=10;
int slope[K]={-3,-2,-1,0,1,2,3,4,5,6};struct Bound{array<int,K>lo,hi;};
int L[19],U[19];vector<T>V;vector<int>M;Bound R[32][32];map<int,Bound>env;long long tables=0,mult=0;
int C2(int x){return x*(x-1)/2;}
vector<T> rows(int r,T c){vector<T>v;int u[3],l[3];for(int j=0;j<3;j++){u[j]=min(18,r+c[j]-46);l[j]=max({0,r-33,c[j]-33});}for(int a=l[0];a<=u[0];a++)for(int b=l[1];b<=u[1];b++){int z=r-a-b;if(z>=l[2]&&z<=u[2])v.push_back({a,b,z});}return v;}
int sq(T x){return x[0]*x[0]+x[1]*x[1]+x[2]*x[2];}
void rec(int at,int d,int s,Bound b,vector<int>&P){
 if(d==7){mult++;auto it=env.find(s);if(it==env.end())env[s]=b;else for(int k=0;k<K;k++){it->second.lo[k]=min(it->second.lo[k],b.lo[k]);it->second.hi[k]=max(it->second.hi[k],b.hi[k]);}return;}
 for(int i=at;i<(int)V.size();i++){Bound q=b;bool ok=true;for(int j:P){if(R[i][j].hi[0]<-1000000){ok=false;break;}for(int k=0;k<K;k++){q.lo[k]+=R[i][j].lo[k];q.hi[k]+=R[i][j].hi[k];}}if(ok){P.push_back(i);rec(i,d+1,s+M[i],q,P);P.pop_back();}}
}
int main(){fill(L,L+19,1000000);fill(U,U+19,-1);for(int a=0;a<=9;a++)for(int b=0;b<=9;b++)for(int c=0;c<=9;c++){int p=a+b+c;if(p>18)continue;bool ok=true;for(int t:{a,b,c})if(p-t>12||(t>=7&&p>18-t))ok=false;if(!ok)continue;int z=C2(a)+C2(b)+C2(c);L[p]=min(L[p],z);U[p]=max(U[p],z);}for(int p=0;p<=18;p++){assert(U[p]>=0);cout<<"slice "<<p<<" "<<L[p]<<" "<<U[p]<<"\n";}
 for(int a=26;a<=38;a++)for(int b=a;b<=38;b++){int c=100-a-b;if(c>=b&&c<=38){V.push_back({a,b,c});M.push_back(a*a+b*b+c*c);}}
 for(int i=0;i<(int)V.size();i++)for(int j=i;j<(int)V.size();j++){T r=V[i],c=V[j];Bound q;q.lo.fill(100000000);q.hi.fill(-100000000);auto A=rows(r[0],c),B=rows(r[1],c);for(T a:A)for(T b:B){T z;bool ok=true;for(int k=0;k<3;k++){z[k]=c[k]-a[k]-b[k];if(z[k]<max({0,r[2]-33,c[k]-33})||z[k]>min(18,r[2]+c[k]-46))ok=false;}if(ok){tables++;int b2=0,l=0,h=0;for(T v:{a,b,z})for(int p:v){b2+=C2(p);l+=L[p];h+=U[p];}for(int k=0;k<K;k++){q.lo[k]=min(q.lo[k],3*l-slope[k]*b2);q.hi[k]=max(q.hi[k],3*h-slope[k]*b2);}}}R[i][j]=R[j][i]=q;}
 vector<int>P;Bound b;b.lo.fill(0);b.hi.fill(0);rec(0,0,0,b,P);for(auto [s,q]:env){int B1=(s-700)/2;for(int k=0;k<K;k++)cout<<"bound "<<B1<<" "<<slope[k]<<" "<<q.lo[k]<<" "<<q.hi[k]<<"\n";}
 cerr<<"tables "<<tables<<" multisets "<<mult<<" B1 "<<env.size()<<" slopes "<<K<<"\n";
}
