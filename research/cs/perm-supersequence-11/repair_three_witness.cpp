// Three-edit exact repair, reusing concrete missing-permutation witnesses
// to discard deletions across many complete three-insertion augmentations.
#include<bits/stdc++.h>
using namespace std;using Key=uint64_t;const int N=11,M=2048,MAX=128;
uint8_t NX[MAX][N],WORST[M][MAX],D[M];vector<Key>WIT[100];long long delnodes=0,tests=0,fast=0,learned=0;unordered_set<string>seen[4];int len;
void makeNext(vector<int>const&w){len=w.size();fill(NX[len],NX[len]+N,len+1);fill(NX[len+1],NX[len+1]+N,len+1);for(int p=len-1;p>=0;p--){memcpy(NX[p],NX[p+1],N);NX[p][w[p]]=p+1;}}
bool present(Key k,int skip=-1){int p=0;for(int i=0;i<N;i++){int x=(k>>(4*i))&15;int q=NX[p][x];if(skip>=0&&q==skip+1)q=NX[q][x];if(q>len)return false;p=q;}return true;}
bool check(vector<int>const&w,Key&key){makeNext(w);D[0]=0;for(int m=1;m<M;m++){int v=0;for(int q=m;q;q&=q-1){int x=__builtin_ctz(q);v=max(v,int(NX[D[m^(1<<x)]][x]));}D[m]=v;}if(D[M-1]<=len)return true;int m=M-1,i=N-1;key=0;while(m){int x0=-1;for(int q=m;q;q&=q-1){int x=__builtin_ctz(q);if(NX[D[m^(1<<x)]][x]==D[m]){x0=x;break;}}assert(x0>=0);key|=Key(x0)<<(4*i--);m^=1<<x0;}assert(!present(key));return false;}
vector<Key> missing_list(vector<int>const&w,int cap){makeNext(w);memset(WORST,255,sizeof(WORST));auto worst=[&](auto&&self,int S,int p)->int{if(!S||p>len)return p;auto&v=WORST[S][p];if(v!=255)return v;int z=0;for(int q=S;q;q&=q-1){int x=__builtin_ctz(q);z=max(z,int(NX[self(self,S^(1<<x),p)][x]));}v=z;return z;};vector<Key>R;
 auto walk=[&](auto&&self,int S,int p,Key code,int depth)->void{if((int)R.size()>=cap)return;if(!S){if(p>len)R.push_back(code);return;}if(p<=len&&worst(worst,S,p)<=len)return;for(int q=S;q;q&=q-1){int x=__builtin_ctz(q);self(self,S^(1<<x),NX[p][x],code|(Key(x)<<(4*depth)),depth+1);}};walk(walk,M-1,0,0,0);return R;}
string str(vector<int>const&w){string s;for(int x:w)s+=char('A'+x);return s;}
void seed(vector<int>const&w){long long n=0;for(int j=0;j<(int)w.size();j++){auto v=w;v.erase(v.begin()+j);auto R=missing_list(v,24);makeNext(w);for(auto k:R)if(present(k))WIT[j].push_back(k);n+=WIT[j].size();}cout<<"seed witness total "<<n<<endl;}
bool deletions(vector<int>const&v,vector<int>const&id,int k){
 if(!k){Key z;assert(check(v,z));ofstream o("answer-three-witness.txt");for(int a:v)o<<a+1<<" ";o<<"\n";return true;}
 // All newly inserted occurrences provably mandatory: no two insertions
 // alone repaired the original six missing permutations.
 if(!seen[k].insert(str(v)).second)return false;delnodes++;makeNext(v);
 // Use exact reusable witness permutations to prefilter all old positions.
 vector<int>may;
 for(int j=0;j<(int)v.size();j++)if(id[j]>=0){int x=id[j];auto &R=WIT[x];bool ok=true;
  for(int i=0;i<(int)R.size();i++)if(!present(R[i],j)){if(i)swap(R[i],R[0]);ok=false;fast++;break;}
  if(ok)may.push_back(j);
 }
 for(int j:may){auto z=v;z.erase(z.begin()+j);Key p;tests++;if(!check(z,p)){auto &R=WIT[id[j]];if(find(R.begin(),R.end(),p)==R.end()){R.insert(R.begin(),p);learned++;}continue;}
  auto I=id;I.erase(I.begin()+j);if(deletions(z,I,k-1))return true;
 }
 return false;
}
uint8_t trans[32][102][102][12];
int main(int ac,char**av){ifstream f(av[1]);vector<int>w;for(int x;f>>x;)w.push_back(x-1);int L=w.size();ifstream h(av[2]);vector<array<int,11>>P;for(string s;h>>s;){assert(s.size()==11);array<int,11>p;for(int i=0;i<11;i++)p[i]=s[i]-'A';P.push_back(p);}assert(P.size()<=32&&P.size()==missing_list(w,32).size());seed(w);
 for(int i=0;i<(int)P.size();i++)for(int p=0;p<=L;p++)for(int k=0;k<=11;k++){int z=k;trans[i][p][p][k]=z;for(int q=p+1;q<=L;q++){if(z<11&&w[q-1]==P[i][z])z++;trans[i][p][q][k]=z;}}
 auto t=chrono::steady_clock::now();long long tested=0,feasiblePairs=0,augmented=0;
 for(int p=0;p<=L;p++)for(int q=p;q<=L;q++)for(int x=0;x<11;x++)for(int y=0;y<11;y++){
  if(p==q&&x==y)continue;tested++;int bads[32],nb=0;
  for(int i=0;i<(int)P.size();i++){int k=trans[i][0][p][0];if(k<11&&P[i][k]==x)k++;k=trans[i][p][q][k];if(k<11&&P[i][k]==y)k++;if(trans[i][q][L][k]!=11)bads[nb++]=i;}
  if(!nb){cerr<<"unexpected 2-insertion solution"<<endl;return 1;}
  auto v=w;v.insert(v.begin()+p,x);v.insert(v.begin()+q+1,y);int l[11],r[11];fill(l,l+11,q+2);fill(r,r+11,L+2);int possible=2047;
  for(int b=0;b<nb&&possible;b++){auto &P0=P[bads[b]];int F[12],G[12];F[0]=0;for(int i=0;i<11;i++){int j=F[i];while(j<L+2&&v[j]!=P0[i])j++;F[i+1]=j+1;}
   G[11]=L+2;for(int i=10;i>=0;i--){int j=G[i+1]-1;while(j>=0&&v[j]!=P0[i])j--;G[i]=j;}
   for(int i=0;i<11;i++){int z=P0[i];if(!(possible>>z&1))continue;l[z]=max(l[z],F[i]);r[z]=min(r[z],G[i+1]);if(l[z]>r[z])possible&=~(1<<z);}
  }
  if(!possible)continue;feasiblePairs++;
  vector<int>id(L);iota(id.begin(),id.end(),0);id.insert(id.begin()+p,-1);id.insert(id.begin()+q+1,-1);
  for(int z=0;z<11;z++)if(possible>>z&1)for(int j=l[z];j<=r[z];j++){if((j&&v[j-1]==z)||(j<int(v.size())&&v[j]==z))continue;auto u=v;u.insert(u.begin()+j,z);auto I=id;I.insert(I.begin()+j,-1);augmented++;
   if(deletions(u,I,3)){cout<<"FOUND pairs "<<tested<<" feasible "<<feasiblePairs<<" complete "<<augmented<<" delnodes "<<delnodes<<" tests "<<tests<<" fast "<<fast<<" learned "<<learned<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;}
  }
  if(feasiblePairs%1000==0)cout<<"progress pairs "<<tested<<" feasible "<<feasiblePairs<<" complete "<<augmented<<" delnodes "<<delnodes<<" tests "<<tests<<" fast "<<fast<<" learned "<<learned<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"EXACT no radius3 repair: pairs "<<tested<<" feasible "<<feasiblePairs<<" complete augmentations "<<augmented<<" deletion nodes "<<delnodes<<" tests "<<tests<<" fast "<<fast<<" learned "<<learned<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
