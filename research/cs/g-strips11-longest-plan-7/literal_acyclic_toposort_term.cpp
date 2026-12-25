// Random-topological-sort probability mass summed over canonical DAGs
// consistent with a fixed complement pairing in one topological order.
// Independent row maximum-parent choices are assigned lazily using
// weighted subset-zeta transform. Exact upward/downward fixed-point bounds.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;
string str(U x){if(!x)return"0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
using A=array<int,14>;
pair<U,U> mass(A const&mate,int n=14,A const*threshold=nullptr){
 int var[14]{},m=0;for(int i=0;i<n;i++)if(i<mate[i])var[i]=var[mate[i]]=m++;
 int ready[15][14]{};
 for(int i=0;i<=n;i++){int seen[7]{};for(int k=0;k<i;k++)seen[var[k]]++;
  for(int j=i;j<n;j++){int r=1;for(int k=0;k<m;k++)if(k!=var[j])r*=1+seen[k];ready[i][j]=r+int(mate[j]<i);}}
 if(threshold){for(int j=0;j<n;j++)if((*threshold)[j]>=0){
  int k=(*threshold)[j]+1,sub=ready[k-1][j];
  for(int i=0;i<=j;i++)ready[i][j]=i<k?0:ready[i][j]-sub;
 }}
 constexpr U S=U(1)<<24;alignas(64) U lo[1<<14],hi[1<<14];
 // Empty maximum parent position (h=-1) has multiplicity1. Others deferred.
 int blocked=0;for(int j=0;j<n;j++)if(ready[0][j]==0)blocked|=1<<j;
 for(int s=0;s<(1<<n);s++)lo[s]=hi[s]=(s&blocked)?0:S;
 for(int i=0;i<n;i++){
  int size=1<<(n-i-1);
  for(int s=0;s<size;s++){int k=__builtin_popcount((unsigned)s)+1;lo[s]=lo[2*s+1]/k;hi[s]=(hi[2*s+1]+k-1)/k;}
  for(int j=i+1;j<n;j++){int b=1<<(j-i-1),d=ready[i+1][j]-ready[i][j];assert(d>=0);if(!d)continue;
   for(int a=0;a<size;a+=2*b)for(int q=0;q<b;q++){int s=a+q;lo[s+b]+=lo[s]*d;hi[s+b]+=hi[s]*d;}}
 }
 return {lo[0],hi[0]};
}

using I=__int128_t;
int main(int argc,char**argv){
 int begin=argc>2?atoi(argv[2]):0,end=argc>3?atoi(argv[3]):1000000;
 ifstream f(argv[1]);vector<A>V;vector<vector<int>>terms;map<A,set<int>>survivor;A a;int k;
 while(f>>a[0]){for(int j=1;j<14;j++)f>>a[j];f>>k;vector<int>z(k);for(int&x:z)f>>x;V.push_back(a);terms.push_back(z);survivor[a]={z.begin(),z.end()};}
 U l=0,h=0;long long vectors=0,clauses=0,forced=0,calls=0,huge=0;auto t=chrono::steady_clock::now();
 for(int i=begin;i<min(end,(int)V.size());i++){
  // Necessary threshold vector for each surviving terminal assignment.
  vector<A>Vs;
  for(int z:terms[i]){
   A threshold;for(int j=0;j<14;j++)threshold[j]=(z>>j&1)?0:-1; // every terminal effect used
   for(int j=1;j<14;j++)for(int k=j-1;k>=0;k--){
    A p;for(int a=0;a<14;a++)p[a]=a;p[j]=k;for(int a=k;a<j;a++)p[a]=a+1;
    A q;int zz=0;for(int a=0;a<14;a++){q[p[a]]=p[V[i][a]];zz|=(z>>a&1)<<p[a];}
    auto it=survivor.find(q);if(it==survivor.end()||!it->second.count(zz)){threshold[j]=max(threshold[j],k);clauses++;forced+=k==j-1;break;}
   }
   bool dominated=false;for(auto const&w:Vs){bool yes=true;for(int j=0;j<14;j++)yes&=w[j]<=threshold[j];if(yes){dominated=true;break;}}
   if(dominated)continue;
   Vs.erase(remove_if(Vs.begin(),Vs.end(),[&](A const&w){for(int j=0;j<14;j++)if(threshold[j]>w[j])return false;return true;}),Vs.end());
   Vs.push_back(threshold);
  }
  vectors+=Vs.size();
  // Intersection of two threshold boxes is componentwise max. Exact
  // signed inclusion-exclusion over distinct boxes, with interval sums.
  map<A,long long>coef;bool cap=false;
  for(auto&v:Vs){auto old=coef;coef[v]++;for(auto&[w,c]:old){A q;for(int j=0;j<14;j++)q[j]=max(v[j],w[j]);coef[q]-=c;}for(auto it=coef.begin();it!=coef.end();){if(!it->second)it=coef.erase(it);else ++it;}if(coef.size()>1000){cap=true;break;}}
  if(cap){huge++;coef.clear();for(auto&v:Vs)coef[v]=1;} // union bound; lower not valid
  I lo=0,hi=0;
  for(auto&[v,c]:coef){auto[x,y]=mass(V[i],14,&v);calls++;lo+=c>0?I(x)*c:I(y)*c;hi+=c>0?I(y)*c:I(x)*c;}
  assert(hi>=lo&&hi>=0);l+=cap?0:max(I(0),lo);h+=hi;
  if((i-begin+1)%100==0)cout<<"PROGRESS "<<i+1<<" lower "<<str(l)<<" upper "<<str(h)<<" vectors "<<vectors<<" calls "<<calls<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"DONE "<<begin<<" "<<min(end,(int)V.size())<<" lower "<<str(l)<<" upper "<<str(h)<<" scale "<<(1<<24)<<" vectors "<<vectors<<" clauses "<<clauses<<" forced "<<forced<<" calls "<<calls<<" unionbound_fallback "<<huge<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
