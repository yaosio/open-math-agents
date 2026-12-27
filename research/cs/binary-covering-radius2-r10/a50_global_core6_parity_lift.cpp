#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int P[50],core[6]={0,1,2,4,8,15};
vector<U>pairmask[512];int k,dim,M,need;
U row[50],part,diff[50];vector<int>freev;vector<int>order;U chars[512];
int best;U bestbits;long long nodes=0,valid=0;int id=0,limit=10000;
int pc(U x){return __builtin_popcountll(x);}
bool add(U r){
 U z=r&((1ULL<<50)-1);
 while(z){int k=63-__builtin_clzll(z);if(row[k])r^=row[k],z=r&((1ULL<<50)-1);else{row[k]=r;return true;}}
 return !(r>>50);
}
U complete(U v){for(int i=0;i<50;i++)if(row[i]){int b=pc(row[i]&v)&1;if(b!=int(row[i]>>50&1))v^=1ULL<<i;}return v;}
int score(U bits,int cap){
 int s=0;
 for(int d:order){int n=0;for(U p:pairmask[d])n+=pc(p&bits)&1;int m=pairmask[d].size()-n;s+=max(0,need-n)+max(0,need-(d==0)-m);if(s>=cap)return s;}
 for(int u=0;u<M;u++){int n=pc(bits^chars[u]);s+=4*(max(0,16-n)+max(0,n-34));if(s>=cap)return s;}
 return s;
}
void rec(int i,U x){if(i==(int)freev.size()){nodes++;int s=score(x,max(1,best));if(s<best){best=s;bestbits=x;}if(s==0){valid++;if(valid<=limit){cout<<"LIFT "<<id<<" score 0 free "<<freev.size()<<" nodes "<<nodes<<" ";for(int j=0;j<50;j++)cout<<(P[j]|(int(x>>j&1)<<dim))<<",";cout<<endl;}}return;}rec(i+1,x);rec(i+1,x^diff[i]);}
int main(int argc,char**argv){k=atoi(argv[1]);dim=6+k;M=1<<dim;need=1<<(9-dim);int inconsistent=0,capped=0;long long allvalid=0,allnodes=0;
 while(cin>>P[0]){for(int i=1;i<50;i++)cin>>P[i];for(int i=0;i<M;i++)pairmask[i].clear();fill(row,row+50,0);
  for(int i=0;i<50;i++)for(int j=0;j<i;j++)pairmask[P[i]^P[j]].push_back((1ULL<<i)|(1ULL<<j));
  bool ok=true;for(int d=0;d<M;d++)if(pairmask[d].size()==2*need-(d==0)){U r=0;for(U p:pairmask[d])r^=p;if(!add(r|(U(need&1)<<50))){ok=false;break;}}
  for(int i=0;i<6&&ok;i++)ok=add((1ULL<<i)|(U(core[i]>>k&1)<<50));
  uint64_t span=1;for(int i=6;i<50&&ok;i++){int x=P[i]&63;if(!(span>>x&1)){uint64_t t=span;for(int v=0;v<64;v++)if(t>>v&1)span|=1ULL<<(v^x);ok=add(1ULL<<i);}}
  if(!ok){inconsistent++;id++;continue;}
  freev.clear();for(int i=0;i<50;i++)if(!row[i])freev.push_back(i);
  if(freev.size()>24){capped++;id++;continue;}
  part=complete(0);for(int i=0;i<(int)freev.size();i++)diff[i]=part^complete(1ULL<<freev[i]);
  order.clear();for(int d=0;d<M;d++)order.push_back(d);sort(order.begin(),order.end(),[](int a,int b){return pairmask[a].size()<pairmask[b].size();});
  for(int u=0;u<M;u++){chars[u]=0;for(int i=0;i<50;i++)if(__builtin_parity(u&P[i]))chars[u]|=1ULL<<i;}
  best=1e9;nodes=valid=0;rec(0,part);allvalid+=valid;allnodes+=nodes;cout<<"SEED "<<id<<" score "<<best<<" free "<<freev.size()<<" nodes "<<nodes<<" ";for(int i=0;i<50;i++)cout<<(P[i]|(int(bestbits>>i&1)<<dim))<<",";cout<<"\n";id++;
 }
cerr<<"profiles "<<id<<" inconsistent "<<inconsistent<<" capped "<<capped<<" nodes "<<allnodes<<" valid "<<allvalid<<"\n";
}
