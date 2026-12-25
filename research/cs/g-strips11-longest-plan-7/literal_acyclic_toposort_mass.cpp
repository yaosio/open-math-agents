// Random-topological-sort probability mass summed over canonical DAGs
// consistent with a fixed complement pairing in one topological order.
// Independent row maximum-parent choices are assigned lazily using
// weighted subset-zeta transform. Exact upward/downward fixed-point bounds.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;
string str(U x){if(!x)return"0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
using A=array<int,14>;
pair<U,U> mass(A const&mate,int n=14){
 int var[14]{},m=0;for(int i=0;i<n;i++)if(i<mate[i])var[i]=var[mate[i]]=m++;
 int ready[15][14]{};
 for(int i=0;i<=n;i++){int seen[7]{};for(int k=0;k<i;k++)seen[var[k]]++;
  for(int j=i;j<n;j++){int r=1;for(int k=0;k<m;k++)if(k!=var[j])r*=1+seen[k];ready[i][j]=r+int(mate[j]<i);}}
 constexpr U S=U(1)<<24;alignas(64) U lo[1<<14],hi[1<<14];
 // Empty maximum parent position (h=-1) has multiplicity1. Others deferred.
 fill(lo,lo+(1<<n),S);fill(hi,hi+(1<<n),S);
 for(int i=0;i<n;i++){
  int size=1<<(n-i-1);
  for(int s=0;s<size;s++){int k=__builtin_popcount((unsigned)s)+1;lo[s]=lo[2*s+1]/k;hi[s]=(hi[2*s+1]+k-1)/k;}
  for(int j=i+1;j<n;j++){int b=1<<(j-i-1),d=ready[i+1][j]-ready[i][j];assert(d>=0);if(!d)continue;
   for(int a=0;a<size;a+=2*b)for(int q=0;q<b;q++){int s=a+q;lo[s+b]+=lo[s]*d;hi[s+b]+=hi[s]*d;}}
 }
 return {lo[0],hi[0]};
}
int main(int argc,char**argv){int begin=argc>2?atoi(argv[2]):0,end=argc>3?atoi(argv[3]):1000000;ifstream f(argv[1]);vector<A>V;A a;while(f>>a[0]){for(int j=1;j<14;j++)f>>a[j];V.push_back(a);}
 U l=0,h=0;auto t=chrono::steady_clock::now();for(int i=begin;i<min(end,(int)V.size());i++){auto[x,y]=mass(V[i]);assert(x<=y&&~U(0)-l>=x&&~U(0)-h>=y);l+=x;h+=y;if((i-begin+1)%100==0)cout<<"PROGRESS "<<i+1<<" lower "<<str(l)<<" upper "<<str(h)<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
 cout<<"DONE "<<begin<<" "<<min(end,(int)V.size())<<" lower "<<str(l)<<" upper "<<str(h)<<" scale "<<(1<<24)<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
