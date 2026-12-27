// Classify rank5 binary parity-check point sets of size10 via basis exchanges.
#include<bits/stdc++.h>
using namespace std;
using U=uint32_t;unordered_set<U> remaining;
int inv[32],basis[5];
U pack(vector<int>const&c){U x=0;for(int v:c)x|=1u<<(v-1);return x;}
vector<int> unpack(U s){vector<int>v;for(int i=1;i<=31;i++)if((s>>(i-1))&1)v.push_back(i);return v;}
void gen(int a,int k,U mask){if(k==0){remaining.insert(mask);return;}for(int i=a;i<=31;i++)if((i&(i-1))&&i!=0)gen(i+1,k-1,mask|(1u<<(i-1)));}
int main(){
 U base=0;for(int i=0;i<5;i++)base|=1u<<((1<<i)-1);gen(1,5,base);
 cout<<"normalized "<<remaining.size()<<endl;int count=0;vector<U> reps;long long edges=0;
 while(!remaining.empty()){
  U seed=*remaining.begin();remaining.erase(seed);deque<U> q{seed};int orbit=0;U rep=seed;
  while(!q.empty()){
   U s=q.front();q.pop_front();orbit++;rep=min(rep,s);auto C=unpack(s);
   auto push=[&](U t){edges++;if(remaining.erase(t))q.push_back(t);};
   // adjacent axis swaps generate all basis orderings.
   for(int k=0;k<4;k++){
    vector<int> c;for(int v:C){int a=(v>>k)&1,b=(v>>(k+1))&1;if(a!=b)v^=(3<<k);c.push_back(v);}push(pack(c));
   }
   // exchange basis e_i for v with bit i set. This elementary linear map is self-inverse:
   // maps v to e_i, fixes all other basis vectors.
   for(int v:C)if(v&(v-1))for(int i=0;i<5;i++)if(v>>i&1){
    vector<int> c;for(int w:C)c.push_back(w^( (w>>i&1)?(v^(1<<i)):0 ));push(pack(c));
   }
  }
  reps.push_back(rep);count++;
  cout<<"ORBIT "<<count<<" size "<<orbit<<" H ";for(int v:unpack(rep))cout<<v<<",";cout<<endl;
 }
 cout<<"orbits "<<count<<" edges "<<edges<<endl;
}
