#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Mask{ U a=0,b=0,c=0; Mask operator|(const Mask&z)const{return{a|z.a,b|z.b,c|z.c};} bool operator==(const Mask&z)const{return a==z.a&&b==z.b&&c==z.c;} int cnt()const{return __builtin_popcountll(a)+__builtin_popcountll(b)+__builtin_popcountll(c);} void set(int x){if(x<64)a|=1ull<<x;else if(x<128)b|=1ull<<(x-64);else c|=1ull<<(x-128);} };
int mul(int a,int b){int r=0;for(;b;b>>=1){if(b&1)r^=a;a<<=1;if(a&8)a^=11;}return r;}
int move7(int x){return mul(x&7,2)|mul(x>>3&7,2)<<3|mul(x>>6&7,3)<<6|(x&512);} // 2^3=3 in GF8 mod x^3+x+1
vector<vector<int>> O;int idx[1024];Mask M[148][148],single[148],full;long long nodes[8]={};int chosen[7],nO,fixedid;int best=0,found=0;
void search(int k,int lo,Mask m,int n0){
 nodes[k]++;
 if(k==7){int c=m.cnt();if(c>best){best=c;cerr<<"best "<<best<<" / "<<nO<<" ids ";for(int i:chosen)cerr<<i<<' ';cerr<<"\n";}if(m==full){cout<<"SOLUTION ";for(int i:chosen)cout<<i<<' ';cout<<"\n";for(int i:chosen)for(int a:O[i])cout<<a<<' ';cout<<0<<"\n";found++;}return;}
 // Remaining pairs add at most seven orbit classes, new singleton/intra add <= 4.
 int left=7-k,maxadd=left*(4+7*k)+7*left*(left-1)/2;if(m.cnt()+maxadd<nO)return;
 for(int i=lo;i<fixedid;i++){
  if(i==chosen[0]||i==chosen[1]||i==chosen[2])continue;
  if(fixedid-i<left)break;
  Mask z=m|single[i];for(int j=0;j<k;j++)z=z|M[i][chosen[j]];
  chosen[k]=i;search(k+1,i+1,z,n0+(O[i][0]<512));
  if(found)return;
 }
}
int main(){
 // Orbit indices for all nonzero 1023 points, including fixed singleton512.
 fill(idx,idx+1024,-1);
 for(int x=1;x<1024;x++)if(idx[x]<0){int id=O.size(),y=x;vector<int>w;do{idx[y]=id;w.push_back(y);y=move7(y);}while(y!=x);O.push_back(w);}
 nO=O.size();assert(nO==147);
 // original index ordering puts fixed 512 in middle, so remap to last
 fixedid=idx[512];swap(O[fixedid],O.back());for(int i=0;i<nO;i++)for(int x:O[i])idx[x]=i;fixedid=nO-1;
 for(int i=0;i<nO;i++)full.set(i);
 for(int i=0;i<fixedid;i++){
  single[i].set(i);for(int x:O[i])for(int y:O[i])if(x!=y)single[i].set(idx[x^y]);
  assert(single[i].cnt()<=4);
  for(int j=0;j<i;j++){for(int x:O[i])for(int y:O[j])M[i][j].set(idx[x^y]);M[j][i]=M[i][j];assert(M[i][j].cnt()<=7);}
 }
 // Mandatory opposite-bit duplicated W orbit: by GL2(F8) fix
 // normalized representative at finite zero, finite e1 or infinity e1.
 // Rank V=2 required. For finite zero choose first nonzero vector e1 of finite/infinity type;
 // for both e1 possibilities choose next independent e2 of finite/infinity type.
 vector<int> D={64,65,1};
 for(int d:D)for(int f:{0,1})for(int b:{0,1}){
  int v=(d==64?1:8);int w=v|(f?64:0)|(b?512:0);
  chosen[0]=idx[d];chosen[1]=idx[d^512];chosen[2]=idx[w];
  assert(chosen[0]!=chosen[2]&&chosen[1]!=chosen[2]);
  Mask z=single[chosen[0]]|single[chosen[1]]|single[chosen[2]];
  z=z|M[chosen[0]][chosen[1]]|M[chosen[0]][chosen[2]]|M[chosen[1]][chosen[2]];
  search(3,0,z,0);cerr<<"case "<<d<<" "<<f<<" "<<b<<" DONE best "<<best<<" nodes "<<nodes[7]<<"\n";if(found)return 0;
 }
 for(int i=3;i<8;i++)cout<<i<<" "<<nodes[i]<<"\n";
}
