#include<bits/stdc++.h>
using namespace std;int sgn[16][16],p[16],g[16],W[16],rem[17];vector<int> order;long long nodes,full,parents,mark;unordered_set<string> expected,found;int maxSidon(int a){return min(31,a*(a-1)/2-3*max(0,a-7));}
void test(){
 full++;int q[32];for(int i=0;i<16;i++){q[i]=(p[i]+g[i])/2;q[i+16]=(p[i]-g[i])/2;}
 int C[32];for(int z=1;z<32;z++){int c=0;for(int i=0;i<32;i++)if(i<(i^z))c+=q[i]*q[i^z];C[z]=c;if(c<8)return;}
 for(int r=0;r<32;r++){
  int cap=maxSidon(2*q[r]);for(int i=0;i<32;i++)if(i!=r&&q[i])cap+=1+2*min(15,q[i]*(q[i]-1)/2);if(cap<31)continue;
  bool ok=true;for(int z=1;z<32;z++)if(C[z]==8){int singles=2*q[r]*q[r^z],v=0;
   for(int a=0;a<32;a++){int b=a^z;if(a>=b||a==r||b==r)continue;if((q[a]*q[b])&1)v^=a^r;}
   // XOR lives in quotient by z: zero iff its lift is 0 or z.
   bool zero=v==0||v==z;if((singles==0&&!zero)||(singles==2&&zero)){ok=false;break;}
  }if(!ok)continue;
  string k;for(int i=0;i<32;i++)k+=char(q[i^r]);assert(expected.count(k));found.insert(k);mark++;
 }
}
void rec(int d,unsigned span){
 nodes++;if(d==(int)order.size()){for(int w:W)if(w!=-7&&w!=-3&&w!=1&&w!=5)return;test();return;}
 int i=order[d];bool independ=i&&!(span>>i&1);
 for(int x=-p[i];x<=p[i];x+=2){if(independ&&x<0)continue;bool ok=true;
  for(int u=0;u<16;u++){W[u]+=sgn[u][i]*x;if(W[u]-rem[d+1]>5||W[u]+rem[d+1]<-7)ok=false;}
  if(ok){g[i]=x;unsigned sp=span;if(independ&&x)for(int j=0;j<16;j++)if(span>>j&1)sp|=1u<<(j^i);rec(d+1,sp);}
  for(int u=0;u<16;u++)W[u]-=sgn[u][i]*x;
 }
}
int main(){
 ifstream f("a50-rank5-population.txt");string tag;while(f>>tag){string s;for(int i=0,x;i<32;i++){f>>x;s+=char(x);}expected.insert(s);}
 for(int a=0;a<16;a++)for(int b=0;b<16;b++)sgn[a][b]=1-2*(__builtin_popcount(a&b)&1);
 while(cin>>tag){for(int&x:p)cin>>x;parents++;order.clear();fill(g,g+16,0);fill(W,W+16,0);for(int i=0;i<16;i++)if(p[i])order.push_back(i);rem[order.size()]=0;for(int d=order.size()-1;d>=0;d--)rem[d]=rem[d+1]+p[order[d]];rec(0,1);}
 assert(found==expected);cout<<"PASS independent direct population splits "<<parents<<" parents "<<nodes<<" nodes "<<full<<" Walsh-valid splits "<<mark<<" marked "<<found.size()<<" distinct"<<endl;
}
