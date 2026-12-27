#include<bits/stdc++.h>
using namespace std;int n[64],orig[64],cap[64],w[64],par[64][64],lim;long long nodes,tests,pass,limit=3000000;bool capped;unordered_set<string> seen;set<string> solutions;
void go(int left){
 if(++nodes>limit){capped=true;return;}
 string state;for(int x:n)state+=char(x);state+=char(left);if(!seen.insert(state).second)return;
 int bad=0,dir=0,need=0;
 for(int q=1;q<64;q++)if(abs(w[q])>16){int d=(abs(w[q])-16)/2;if(d>left)return;if(d>need)bad=q,dir=w[q]>0?1:-1,need=d;}
 vector<int> check;
 for(int q=0;q<64;q++)if(cap[q]<(q?16:15))check.push_back(q);
 if(!left){
  if(!bad&&check.empty()){
   string z=state.substr(0,64);if(solutions.insert(z).second){pass++;cout<<"PROFILE";for(int a:n)cout<<" "<<a;cout<<endl;}
  }
  return;
 }
 if(!bad&&check.empty()){string z=state.substr(0,64);if(solutions.insert(z).second){pass++;cout<<"PROFILE";for(int a:n)cout<<" "<<a;cout<<endl;}if(left>0)return;}
 // A final one-transfer check prioritizes currently violated capacities.
 if(left==1){
  vector<int> ord=check;for(int q=0;q<64;q++)if(find(check.begin(),check.end(),q)==check.end())ord.push_back(q);
  sort(ord.begin()+check.size(),ord.end(),[](int a,int b){return cap[a]-(a?16:15)<cap[b]-(b?16:15);});
  for(int a=0;a<64;a++)if(n[a]>0&&n[a]<=orig[a])for(int b=0;b<64;b++)if(a!=b&&n[b]>=orig[b]){
   if(bad&&dir*(par[bad][b]-par[bad][a])>=0)continue;tests++;
   bool ok=true;for(int q:ord){int d=n[b^q]-n[a^q]+(q==0?1:q==(a^b)?-1:0);if(cap[q]+d<(q?16:15)){ok=false;break;}}if(!ok)continue;
   for(int q=1;q<64;q++)if(abs(w[q]+par[q][b]-par[q][a])>16){ok=false;break;}if(!ok)continue;
   n[a]--;n[b]++;string z;for(int x:n)z+=char(x);if(solutions.insert(z).second){pass++;cout<<"PROFILE";for(int x:n)cout<<" "<<x;cout<<endl;}n[a]++;n[b]--;
  }return;
 }
 for(int a=0;a<64;a++)if(n[a]>0&&n[a]<=orig[a])for(int b=0;b<64;b++)if(a!=b&&n[b]>=orig[b]){
  if(bad&&dir*(par[bad][b]-par[bad][a])>=0)continue;
  int delta[64];for(int q=0;q<64;q++)delta[q]=n[b^q]-n[a^q]+(q==0?1:q==(a^b)?-1:0);
  n[a]--;n[b]++;for(int q=0;q<64;q++){cap[q]+=delta[q];w[q]+=par[q][b]-par[q][a];}
  go(left-1);for(int q=0;q<64;q++){cap[q]-=delta[q];w[q]-=par[q][b]-par[q][a];}n[a]++;n[b]--;
  if(capped)return;
 }
}
int main(int argc,char**argv){lim=atoi(argv[1]);if(argc>2)limit=stoll(argv[2]);for(int i=0,a;i<50;i++){cin>>a;n[a>>4]++;}copy(n,n+64,orig);for(int q=0;q<64;q++)for(int a=0;a<64;a++)par[q][a]=1-2*(__builtin_popcount(q&a)%2);
 for(int q=0;q<64;q++){int t=0;for(int a=0;a<64;a++){t+=n[a]*n[a^q];w[q]+=n[a]*par[q][a];}cap[q]=(t-(q?0:50))/2;}
 go(lim);cerr<<"radius "<<lim<<" nodes "<<nodes<<" unique states "<<seen.size()<<" last tests "<<tests<<" profiles "<<pass<<" "<<(capped?"CAP":"COMPLETE")<<endl;
}
