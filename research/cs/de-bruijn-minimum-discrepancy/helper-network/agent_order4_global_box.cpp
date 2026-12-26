#include <bits/stdc++.h>
using namespace std;
int K,N; vector<int>w,counts;vector<array<int,8>>prefix;mt19937 R;
int mod(int a){return (a+K)%K;}
int lbl(int p){int a=w[p],b=w[(p+1)%N],c=w[(p+2)%N],d=w[(p+3)%N];return (mod(b-a)*K+mod(c-b))*K+mod(d-c);}
bool update(int l,int r,bool apply=false){auto c=prefix[l];for(int i=l;i<=r;i++){int a=w[i];++c[a];int lo=10000,hi=0;for(int j=1;j<K;j++)lo=min(lo,c[j]),hi=max(hi,c[j]);if(c[0]<hi||c[0]-lo>4||hi-lo>2)return false;if(apply)prefix[i+1]=c;}return true;}
int eval(){fill(counts.begin(),counts.end(),0);int dup=0;for(int i=0;i<N;i++)if(counts[lbl(i)]++)++dup;prefix.assign(N+1,{});assert(update(0,N-1,true));return dup;}
int main(int argc,char**argv){K=atoi(argv[1]);N=K*K*K;R.seed(argc>2?atoi(argv[2]):17);int steps=argc>3?atoi(argv[3]):1000000;
 counts.resize(N);w.resize(N);int old;cin>>old;for(int&i:w)cin>>i;
 int cur=eval(),best=cur;auto bw=w;uniform_real_distribution<double>U;
 for(int t=0;t<steps;t++){
  if(t&&t%100000==0){w=bw;cur=eval();}
  int p=4+R()%(N-4);if(R()%3!=0){for(int i=0;i<6;i++){int a=R()%N;if(counts[lbl(a)]>1){int q=(a+R()%4)%N;if(q>=4)p=q;break;}}}
  int q=4+R()%(N-4);if(R()%2==0){q=p+(int)(R()%(8*K+1))-4*K;if(q<4||q>=N)continue;}
  if(p==q||w[p]==w[q])continue;
  vector<pair<int,int>>swaps={{p,q}};
  if(R()%8==0){int z=4+R()%(N-4);if(z!=p&&z!=q)swaps.emplace_back(q,z);}
  vector<int>positions;int l=N,r=0;
  for(auto [p,q]:swaps){l=min({l,p,q});r=max({r,p,q});for(int j=0;j<4;j++){positions.push_back((p-j+N)%N);positions.push_back((q-j+N)%N);}}
  sort(positions.begin(),positions.end());positions.erase(unique(positions.begin(),positions.end()),positions.end());
  int delta=0;for(int i:positions)if(--counts[lbl(i)]>0)--delta;
  for(auto[p,q]:swaps)swap(w[p],w[q]);
  bool ok=update(l,r);if(ok){for(int i:positions)if(counts[lbl(i)]++)++delta;}
  double temp=0.2+0.9*(1.-double(t%100000)/100000);
  if(ok&&(delta<=0||U(R)<exp(-delta/temp))){
   assert(update(l,r,true));cur+=delta;if(cur<best){best=cur;bw=w;cerr<<K<<" step "<<t<<" missing "<<best<<"\n";if(best==0)break;}
  }
  else{if(ok)for(int i:positions)--counts[lbl(i)];for(auto it=swaps.rbegin();it!=swaps.rend();++it)swap(w[it->first],w[it->second]);for(int i:positions)++counts[lbl(i)];}
  if(t%10000==0){int v=eval();assert(v==cur);}
 }
 w=bw;assert(eval()==best);cout<<best<<"\n";for(int a:w)cout<<a<<" ";cout<<"\n";
}
