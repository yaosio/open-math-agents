#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){int limit=atoi(argv[1]),id=0;array<int,50>Q;set<array<int,50>>sets;long long removal=0,pairs=0,tests=0;while(id<limit&&cin>>Q[0]){for(int i=1;i<50;i++)cin>>Q[i];sort(Q.begin(),Q.end());id++;int r[512]={};for(int i=0;i<50;i++)for(int j=0;j<i;j++)r[Q[i]^Q[j]]++;
 for(int i=0;i<50;i++){if(i&&Q[i]==Q[i-1])continue;for(int j=i+1;j<50;j++){if(j>i+1&&Q[j]==Q[j-1])continue;int rr[512],c[512]={};copy(r,r+512,rr);vector<int>rem;for(int k=0;k<50;k++)if(k!=i&&k!=j){c[Q[k]]++;rem.push_back(Q[k]);rr[Q[i]^Q[k]]--;rr[Q[j]^Q[k]]--;}rr[Q[i]^Q[j]]--;removal++;
 vector<pair<int,int>>D;int sum=0;for(int d=0;d<512;d++){int v=2-(d==0)-rr[d];if(v>0){D.emplace_back(d,v);sum+=v;}}
 if(sum>97)continue;vector<int>R1,R2;for(int p=0;p<512;p++)if(c[p]){R1.push_back(p);if(c[p]>=2)R2.push_back(p);}
 // First added point must contribute at least ceil((total-deficit-1)/2)
 // old-new pairs for one of the two added points. Do not force order by
 // numerical a<=b in this variant; select the better-contributing one.
 for(int a=0;a<512;a++)if(c[a]<2){int score=0;for(auto [d,v]:D)score+=min(v,c[a^d]);if(2*score+1<sum)continue;
 vector<pair<int,int>>E;int left=0,bestd=-1,maxneed=0;for(auto [d,v]:D){int n=v-c[a^d];if(n>0){E.emplace_back(d,n);left+=n;if(n>maxneed){maxneed=n;bestd=d;}}}
 if(left>49||maxneed>3)continue;vector<int>B;
 if(bestd<0){for(int b=0;b<512;b++)B.push_back(b);}
 else{
  if(maxneed<=2){auto&R=maxneed==1?R1:R2;for(int y:R)B.push_back(y^bestd);}
  if(c[a]>=maxneed-1)B.push_back(a^bestd);
 }
 sort(B.begin(),B.end());B.erase(unique(B.begin(),B.end()),B.end());
 for(int b:B){pairs++;if(c[b]+(a==b)>=2)continue;int gain=0;for(auto [d,v]:D)gain+=min(v,c[b^d]);if(gain>score||(gain==score&&b<a))continue;
 bool ok=true;for(auto [d,v]:E)if(c[b^d]+((a^b)==d)<v){ok=false;break;}if(!ok)continue;tests++;
 array<int,50>N;copy(rem.begin(),rem.end(),N.begin());N[48]=a;N[49]=b;sort(N.begin(),N.end());if(sets.insert(N).second){for(int p:N)cout<<p<<" ";cout<<endl;}
 }
 }
 }}
 }
 cerr<<"inputs "<<id<<" removals "<<removal<<" candidate pairs "<<pairs<<" exact capacity pass "<<tests<<" unique "<<sets.size()<<endl;
}
