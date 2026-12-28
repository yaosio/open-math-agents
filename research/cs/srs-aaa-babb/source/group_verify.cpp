// Exact verifier of candidate DFA restricted to identity in the free
// class-two exponent-three group on 3 generators (729 elements).
// Reads N, N rows of 3 transitions, and N binary accept flags.
// Outputs + seed, - target, > implication; no output means invariant verified.
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <queue>
#include <string>
#include <algorithm>
using namespace std;
int G=729; vector<array<int,3>> T;vector<int> F;int N;
array<int,6> digits(int x){array<int,6>d{};for(auto &v:d){v=x%3;x/=3;}return d;}
int num(array<int,6>d){int v=0;for(int i=5;i>=0;i--)v=3*v+d[i]%3;return v;}
int mul(int x,int y){auto a=digits(x),b=digits(y),d=a;for(int i=0;i<6;i++)d[i]+=b[i];d[3]+=a[0]*b[1];d[4]+=a[0]*b[2];d[5]+=a[1]*b[2];return num(d);}
int gen[3]={1,3,9}, inv[729],gstep[729][3],phi[729];
int eval(int i,string v){for(char c:v)i=T[i][c-'0'];return i;}
void setup(){for(int x=0;x<G;x++){assert(mul(mul(x,x),x)==0);inv[x]=mul(x,x);for(int c=0;c<3;c++)gstep[x][c]=mul(x,gen[c]);}
 int im[3]={gen[1],mul(gen[0],gen[2]),mul(gen[0],gen[0])};fill(phi,phi+G,-1);phi[0]=0;queue<int>Q;Q.push(0);while(!Q.empty()){int x=Q.front();Q.pop();for(int c=0;c<3;c++){int y=gstep[x][c],z=mul(phi[x],im[c]);if(phi[y]<0){phi[y]=z;Q.push(y);}else assert(phi[y]==z);}}
 for(int x=0;x<G;x++)assert(phi[x]>=0);}
bool seedtarget(){
 // 000 always group identity; seed strings are blocks of zeros in threes then 1, count1 multiple3.
 vector<string>W(N*6);vector<char>V(N*6);queue<int>Q;V[0]=1;Q.push(0);bool bad=false;
 while(!Q.empty()){int z=Q.front();Q.pop();int i=z/6,k=z%3,last=(z/3)%2;if(last&&k==0&&!F[i]){cout<<"+ "<<W[z]<<"\n";bad=true;break;}
  for(int c=0;c<2;c++){int y=c?(T[i][1]*6+3+(k+1)%3):(eval(i,"000")*6+k);if(!V[y]){V[y]=1;W[y]=W[z]+(c?"1":"000");Q.push(y);}}}
 int p=eval(0,"222");string w="222";vector<char>S(N);while(!S[p]){if(F[p]){cout<<"- "<<w<<"\n";bad=true;break;}S[p]=1;p=eval(p,"222");w+="222";}return bad;}
int ix(int p,int r,int m,int bd,int h){return ((((p*N+r)*3+m)*2+bd)*G+h);}
struct IE{int prev=-2;char in=0;int zeros=0;char out=0;};
bool image(){
 int K=N*N*6*G,st=ix(0,0,0,1,0);vector<IE>V(K);queue<int>Q;V[st].prev=-1;Q.push(st);int found=0;
 while(!Q.empty()){
  int z=Q.front();Q.pop();int h=z%G,k=z/G,bd=k%2; k/=2;int m=k%3;k/=3;int r=k%N,p=k/N;
  if(bd&&h==0&&F[p]&&!F[r]){string x,y;for(int j=z;V[j].prev>=0;j=V[j].prev){auto a=V[j];x+=a.in;if(a.out){y+=a.out;y+=string(a.zeros,'0');}}
   reverse(x.begin(),x.end());reverse(y.begin(),y.end());cout<<"> "<<x<<" "<<y<<"\n";if(++found>=12)return true;}
  int a=ix(T[p][2],r,(m+1)%3,0,gstep[h][2]);if(V[a].prev==-2){V[a]={z,'2',0,0};Q.push(a);}
  for(int b=0;b<2;b++){int c=(b-m+3)%3,j=eval(r,string(c,'0'));vector<char>S(N);while(!S[j]){S[j]=1;a=ix(T[p][b],T[j][b+1],0,1,gstep[h][b]);if(V[a].prev==-2){V[a]={z,char('0'+b),c,char('1'+b)};Q.push(a);}c+=3;j=eval(j,"000");}}
 }return found>0;}
struct PE{int prev=-2;char c=0;};
int px(int a,int b,int g){return (a*N+b)*G+g;}
vector<PE> pairReach(int a,int b){vector<PE>V(N*N*G);int st=px(a,b,0);V[st].prev=-1;queue<int>Q;Q.push(st);while(!Q.empty()){int z=Q.front();Q.pop();int g=z%G,k=z/G,j=k%N,i=k/N;for(int c=0;c<3;c++){int y=px(T[i][c],T[j][c],gstep[g][c]);if(V[y].prev==-2){V[y]={z,char('0'+c)};Q.push(y);}}}return V;}
string unwind(const vector<PE>&V,int z){string w;while(V[z].prev>=0){w+=V[z].c;z=V[z].prev;}reverse(w.begin(),w.end());return w;}
void rotation(){vector<vector<PE>> L,R;for(int i=0;i<N;i++){L.push_back(pairReach(0,i));R.push_back(pairReach(i,0));}vector<pair<string,string>>out;
 for(int p=0;p<N;p++)for(int r=0;r<N;r++)for(int g=0;g<G;g++){
  int x=-1,y=-1;
  for(int j=0;j<N;j++){int a=px(p,j,g);if(!F[j]&&L[r][a].prev!=-2){x=a;break;}}
  if(x<0)continue;
  for(int j=0;j<N;j++){int b=px(j,r,inv[g]);if(F[j]&&R[p][b].prev!=-2){y=b;break;}}
  if(y<0)continue;
  string a=unwind(L[r],x),b=unwind(R[p],y);out.push_back({a+b,b+a});
 }
 sort(out.begin(),out.end(),[](auto&a,auto&b){return a.first.size()<b.first.size();});int n=0;
 for(auto &[x,y]:out){cout<<"> "<<x<<" "<<y<<"\n";if(++n>=8)break;}}
int main(){cin>>N;T.resize(N);F.resize(N);for(auto&row:T)for(auto&x:row)cin>>x;for(auto&x:F)cin>>x;setup();if(seedtarget())return 0;if(image())return 0;rotation();}
