#include <bits/stdc++.h>
using namespace std;
int K,N; vector<int>w,counts,block,starts,bends;mt19937 R;
int mod(int a){return (a%K+K)%K;}
int lbl(int p){int a=w[p],b=w[(p+1)%N],c=w[(p+2)%N],d=w[(p+3)%N];return (mod(b-a)*K+mod(c-b))*K+mod(d-c);}
bool safe(int b){int c[10]={};for(int i=starts[b];i<bends[b];++i){int a=w[i];++c[a];for(int j=1;j<K;j++)if(c[0]<c[j]||c[0]-c[j]>4)return false;int lo=10,hi=0;for(int j=1;j<K;j++)lo=min(lo,c[j]),hi=max(hi,c[j]);if(hi-lo>2)return false;}return true;}
int eval(){fill(counts.begin(),counts.end(),0);int dup=0;for(int i=0;i<N;i++)if(counts[lbl(i)]++)++dup;return dup;}
void generate(){
 w.clear();starts.clear();bends.clear();block.clear();
 auto push=[&](vector<int>v){int idx=starts.size();starts.push_back(w.size());w.insert(w.end(),v.begin(),v.end());bends.push_back(w.size());block.insert(block.end(),v.size(),idx);};
 vector<int>special(4,0);for(int r=0;r<2;r++){vector<int>v;for(int a=1;a<K;a++)v.push_back(a),v.push_back(a);shuffle(v.begin(),v.end(),R);special.insert(special.end(),v.begin(),v.end());}push(special);
 int rounds=K*K-4;while(rounds){int t=min(2,rounds);vector<int>v(t,0),u;for(int a=1;a<K;a++)for(int r=0;r<t;r++)u.push_back(a);shuffle(u.begin(),u.end(),R);v.insert(v.end(),u.begin(),u.end());push(v);rounds-=t;}
 assert(w.size()==N);for(int b=0;b<(int)starts.size();b++)assert(safe(b));
}
int main(int argc,char**argv){K=atoi(argv[1]);N=K*K*K;R.seed(argc>2?atoi(argv[2]):17);int steps=argc>3?atoi(argv[3]):1000000;
 counts.resize(N);generate();int cur=eval(),best=cur;auto bw=w;uniform_real_distribution<double>U;
 for(int t=0;t<steps;t++){
  if(t&&t%50000==0){w=bw;cur=eval();}
  vector<int>positions;vector<pair<int,int>>swaps;
  int p=R()%N,b=block[p];if((R()%20)==0){int x=1+R()%(starts.size()-1),y=1+R()%(starts.size()-1);if(x==y||bends[x]-starts[x]!=bends[y]-starts[y])continue;for(int i=0;i<bends[x]-starts[x];i++)swaps.emplace_back(starts[x]+i,starts[y]+i);}else{int q=starts[b]+R()%(bends[b]-starts[b]);if(w[p]==w[q]||p==q)continue;if(b==0&&(p<4||q<4))continue;swaps.emplace_back(p,q);}
  for(auto [p,q]:swaps)for(int r=0;r<4;r++){positions.push_back((p-r+N)%N);positions.push_back((q-r+N)%N);}
  sort(positions.begin(),positions.end());positions.erase(unique(positions.begin(),positions.end()),positions.end());
  int delta=0;for(int i:positions)if(--counts[lbl(i)]>0)--delta;
  for(auto[p,q]:swaps)swap(w[p],w[q]);
  bool ok=swaps.size()>1||safe(b);if(ok){for(int i:positions)if(counts[lbl(i)]++)++delta;}
  double temp=0.15+1.4*(1.-double(t%50000)/50000);
  if(ok&&(delta<=0||U(R)<exp(-delta/temp))){cur+=delta;if(cur<best){best=cur;bw=w;cerr<<K<<" step "<<t<<" missing "<<best<<"\n";if(best==0)break;}}
  else{if(ok)for(int i:positions)--counts[lbl(i)];for(auto[p,q]:swaps)swap(w[p],w[q]);for(int i:positions)++counts[lbl(i)];}
  if(t%10000==0){int v=eval();assert(v==cur);}
 }
 w=bw;assert(eval()==best);for(int b=0;b<(int)starts.size();b++)assert(safe(b));cout<<best<<"\n";for(int a:w)cout<<a<<" ";cout<<"\n";
}
