// Exact four-context reach-equivalence domination and weighted quotient
// upper bound for a fixed five-variable core. Arbitrary control of
// two added variables; result only exact if no surviving tuples.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;constexpr U full=~U(0);
U T[10],OLD[10];using Mask=array<U,10>;
U step(U f,Mask const&m,bool rev=false){U x=0;for(int i=0;i<5;i++){int z=1<<i;if(!rev)x|=((f&m[2*i])>>z)|((f&m[2*i+1])<<z);else x|=((f<<z)&m[2*i])|((f>>z)&m[2*i+1]);}return x;}
struct Slice{array<U,32>R{};array<uint8_t,32>cid{};array<uint8_t,32>weight{};array<U,32>dag{};int nc=0,sum=0;};
Slice build(Mask const&m){Slice s;int D[32][32];for(int a=0;a<32;a++){fill(D[a],D[a]+32,255);U f=1u<<a,z=f;int d=0;while(f){for(U q=f;q;q&=q-1)D[a][__builtin_ctz(q)]=d;f=step(f,m)&~z;z|=f;d++;}s.R[a]=z;}
 // SCC ids in reverse topological order (sinks first).
 U pending=full;while(pending){int a=-1;for(U q=pending;q;q&=q-1){int x=__builtin_ctz(q);U c=0;for(U z=s.R[x];z;z&=z-1){int y=__builtin_ctz(z);if(s.R[y]>>x&1)c|=1u<<y;}if(!(s.R[x]&pending&~c)){a=x;break;}}assert(a>=0);U C=0;for(U z=s.R[a];z;z&=z-1){int y=__builtin_ctz(z);if(s.R[y]>>a&1)C|=1u<<y;}
  int d=0;for(U q=C;q;q&=q-1){int x=__builtin_ctz(q);s.cid[x]=s.nc;for(U z=C;z;z&=z-1)d=max(d,D[x][__builtin_ctz(z)]);}
  s.weight[s.nc]=d+1;s.sum+=d+1;U adj=step(C,m)&~C;for(U q=adj;q;q&=q-1){int y=__builtin_ctz(q);assert(!(pending>>y&1));s.dag[s.nc]|=1u<<s.cid[y];}
  s.nc++;pending&=~C;
 }return s;}
bool canon(array<int,4>x){for(int flip=0;flip<4;flip++)for(int sw=0;sw<2;sw++){array<int,4>y{};for(int i=0;i<4;i++){int j=i^flip;if(sw)j=((j&1)<<1)|(j>>1);y[j]=x[i];}if(y<x)return false;}return true;}
int main(int argc,char**argv){
 for(int p=0;p<10;p++)for(int u=0;u<32;u++)if((u>>(p/2)&1)==p%2)T[p]|=1u<<u;for(int e=0;e<10;e++)OLD[e]=T[e^1];
 ifstream f(argv[1]);Mask base{};int p,e;while(f>>p>>e)base[e]|=T[p]&OLD[e];int uncond=0;for(int e=0;e<10;e++)if(base[e]==OLD[e])uncond|=1<<e;
 vector<Slice>A(1024);vector<int>M;map<array<U,32>,vector<int>>classes;int strong=0;
 for(int m=0;m<1024;m++)if(!(m&uncond)){Mask g=base;for(int e=0;e<10;e++)if(m>>e&1)g[e]=OLD[e];A[m]=build(g);if(A[m].nc==1)strong++;auto&C=classes[A[m].R];bool dom=false;for(int c:C)if((c&m)==c){dom=true;break;}if(!dom){C.push_back(m);M.push_back(m);}}
 cout<<"slice classes "<<classes.size()<<" minimal masks "<<M.size()<<" strong masks "<<strong<<endl;
 // When a core is strong in every context, project entire controlled block.
 if(A[0].nc==1){cout<<"EXACT fully controlled core"<<endl;return 0;}
 unsigned long long estimate=1;for(int j=0;j<4;j++)estimate*=M.size();
 if(estimate>500000000ULL){cout<<"UNKNOWN tuple estimate "<<estimate<<endl;return 0;}
 // Fixed pair (slice, union) weight contribution, lazily cached.
 vector<array<uint8_t,32>>W(1024*1024);vector<uint8_t>made(1024*1024);
 auto weights=[&](int m,int u)->array<uint8_t,32>const&{int idx=m*1024+u;if(!made[idx]){auto&w=W[idx];auto&s=A[m];auto&v=A[u];bool seen[32]{};for(int x=0;x<32;x++)if(!seen[s.cid[x]]){seen[s.cid[x]]=true;w[v.cid[x]]+=s.weight[s.cid[x]];}made[idx]=1;}return W[idx];};
 long long count=0,cut=0,control=0,surv=0;int best=0;auto start=chrono::steady_clock::now();
 for(int a:M)for(int b:M)if(a<=b)for(int c:M)if(a<=c&&b<=c)for(int d:M)if(a<=d){
  array<int,4>x={a,b,c,d};if(!canon(x))continue;count++;
  if(A[a].nc==1&&A[b].nc==1&&A[c].nc==1&&A[d].nc==1){control++;continue;}
  int u=a|b|c|d;auto&w0=weights(a,u),&w1=weights(b,u),&w2=weights(c,u),&w3=weights(d,u);int D[32]{},B=0;auto&v=A[u];
  for(int j=0;j<v.nc;j++){int z=0;for(U q=v.dag[j];q;q&=q-1)z=max(z,D[__builtin_ctz(q)]);D[j]=z+w0[j]+w1[j]+w2[j]+w3[j];B=max(B,D[j]-1);}
  best=max(best,B);if(B<51)cut++;else surv++;
 }
 cout<<"DONE tuples "<<count<<" strong "<<control<<" weighted cut "<<cut<<" residual "<<surv<<" max upper "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 if(!surv)cout<<"EXACT no51 for all four independent slice masks/pivot guards"<<endl;else cout<<"UNKNOWN residual tuples not solved"<<endl;
}
