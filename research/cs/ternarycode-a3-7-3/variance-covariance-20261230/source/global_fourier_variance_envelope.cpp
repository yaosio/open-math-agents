// Exact ternary variance charge relaxation. For each support k<=5,
// minimize over ALL off-diagonal entries in the restricted covariance
// form. Any actual covariance matrix is one of these; allowing each
// support independent only weakens the constraint.
#include<bits/stdc++.h>
using namespace std;using T=array<int,3>;vector<T>V;vector<int>M,var;map<int,set<T>> patterns;int charge[8][3];
int mod(int x){int v=x%3;return v<0?v+3:v;}
int C(int n,int k){if(k<0||k>n)return 0;int r=1;for(int i=1;i<=k;i++)r=r*(n-i+1)/i;return r;}
void rec(int at,int n,int m,T p){
 if(n==7){assert((m-700)%2==0);patterns[(m-700)/2].insert(p);return;}
 for(int i=at;i<(int)V.size();i++){T q=p;q[var[i]]++;rec(i,n+1,m+M[i],q);}
}
int main(){
 for(int k=1;k<=5;k++){vector<pair<int,int>>edges;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)edges.emplace_back(i,j);
  int n=1;for(auto e:edges)n*=3;int signs=1<<(k-1);vector<vector<int>>s(signs,vector<int>(edges.size()));
  for(int w=0;w<signs;w++)for(int j=0;j<(int)edges.size();j++){auto[a,b]=edges[j];int x=a?(1+((w>>(a-1))&1)):1,y=b?(1+((w>>(b-1))&1)):1;s[w][j]=(2*x*y)%3;}
  for(int d=0;d<3;d++)charge[k][d]=1000000;
  for(int m=0;m<n;m++){vector<int>c(edges.size());int z=m;for(int&i:c)i=z%3,z/=3;int base[3]={};
   for(auto &w:s){int q=0;for(int j=0;j<(int)c.size();j++)q+=w[j]*c[j];for(int d=0;d<3;d++)base[d]+=mod(2*(d+q));}
   for(int d=0;d<3;d++)charge[k][d]=min(charge[k][d],base[d]);
  }
  cout<<"charge "<<k;for(int d=0;d<3;d++)cout<<" "<<charge[k][d];cout<<"\n";
 }
 // For k6,7 we only use the exact mod3 residue of sum over signs:
 // 2^(k-1) is invertible mod3; off-diagonal contribution sums to zero.
 for(int k=6;k<=7;k++)for(int d=0;d<3;d++)charge[k][d]=mod(2*(1<<(k-1))*d);
 for(int a=26;a<=38;a++)for(int b=a;b<=38;b++){int c=100-a-b;if(c<b||c>38)continue;V.push_back({a,b,c});M.push_back(a*a+b*b+c*c);int mu=mod(b+2*c);var.push_back(mod(b+c-mu*mu));}
 rec(0,0,0,{0,0,0});long long n=0;
 for(auto [b,Ps]:patterns)for(T p:Ps){n++;cout<<"pattern "<<b<<" "<<p[0]<<" "<<p[1]<<" "<<p[2];
  for(int k=1;k<=7;k++){int total=0;for(int a=0;a<=p[0];a++)for(int b=0;b<=p[1];b++){int c=k-a-b;if(c<0||c>p[2])continue;total+=C(p[0],a)*C(p[1],b)*C(p[2],c)*charge[k][mod(b+2*c)];}cout<<" "<<total;}
  cout<<"\n";
 }
 cerr<<"B1 "<<patterns.size()<<" B1/variance patterns "<<n<<"\n";
}
