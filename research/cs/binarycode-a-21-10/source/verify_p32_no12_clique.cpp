// Rank20 singleton span: forced radical and isotropic coordinate duals.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;constexpr U ALL=(1u<<23)-1,FIRST=(1u<<22)-1;U A[23],K[22],deg,qm;int parity(U x){return __builtin_parity(x);}
int bil(U x,U y){int r=0;for(;x;x&=x-1)r^=parity(K[__builtin_ctz(x)]&y);return r;}
int q(U x){int r=parity(x&qm);for(;x;x&=x-1){int i=__builtin_ctz(x);r^=parity(K[i]&(x^(1u<<i)));}return r;}
int decomp(vector<U>&sym,vector<U>&rad){
 // independent direct congruence updates, original first22 coefficient basis
 int M[22][22];U V[22];for(int i=0;i<22;i++){V[i]=1u<<i;for(int j=0;j<22;j++)M[i][j]=(K[i]>>j)&1;}
 auto sw=[&](int a,int b){if(a==b)return;for(int k=0;k<22;k++)swap(M[a][k],M[b][k]);for(int k=0;k<22;k++)swap(M[k][a],M[k][b]);swap(V[a],V[b]);};
 int r=0;for(;r<22;r+=2){int i=-1,j=-1;for(int x=r;x<22&&i<0;x++)for(int y=x+1;y<22;y++)if(M[x][y]){i=x;j=y;break;}if(i<0)break;sw(r,i);sw(r+1,j);sym.push_back(V[r]);sym.push_back(V[r+1]);
 for(int x=r+2;x<22;x++){if(M[x][r+1])V[x]^=V[r];if(M[x][r])V[x]^=V[r+1];}
 for(int x=r+2;x<22;x++)for(int y=r+2;y<22;y++)M[x][y]^=(M[x][r]&M[y][r+1])^(M[x][r+1]&M[y][r]);
 for(int x=r+2;x<22;x++)M[x][r]=M[r][x]=M[x][r+1]=M[r+1][x]=0;
 }for(int i=r;i<22;i++)rad.push_back(V[i]);return r;
}
// Independent vector adjacency and greedy coloring clique search.
vector<vector<unsigned char>> compat;
bool clq(vector<int>P,int need){if((int)P.size()<need)return false;if(need<=1)return !P.empty();vector<int>ord,bd;int col=0;while(!P.empty()){col++;vector<int>ind,rest;for(int v:P){bool ok=true;for(int u:ind)if(compat[v][u]){ok=false;break;}if(ok){ind.push_back(v);ord.push_back(v);bd.push_back(col);}else rest.push_back(v);}P.swap(rest);}
for(int i=(int)ord.size()-1;i>=0;i--){if(bd[i]<need)return false;vector<int>next;for(int j=0;j<i;j++)if(compat[ord[i]][ord[j]])next.push_back(ord[j]);if(clq(next,need-1))return true;}return false;}
bool bitclique(vector<U>&V){sort(V.begin(),V.end());V.erase(unique(V.begin(),V.end()),V.end());int m=V.size();if(m<21)return false;compat.assign(m,vector<unsigned char>(m));vector<int>P;for(int i=0;i<m;i++){U a=((V[i]&0x55555u)<<1)|((V[i]&0xAAAAAu)>>1);for(int j=0;j<i;j++)compat[i][j]=compat[j][i]=parity(a&V[j]);P.push_back(i);}
bool change=true;while(change){change=false;vector<int>keep;for(int i:P){int d=0;for(int j:P)d+=compat[i][j];if(d>=20)keep.push_back(i);else change=true;}P.swap(keep);}return clq(P,21);}
int main(int argc,char**argv){ifstream f(argv[1]),p(argv[2]);ofstream o(argv[3]),go(argv[4]);string l;long long n=0,keep=0,total=0,ret=0;map<int,long long>hist,rem;auto st=chrono::steady_clock::now();while(f>>l){fill(A,A+23,0);int k=0;for(int j=1;j<23;j++)for(int i=0;i<j;i++,k++)if((l[1+k/6]-63)>>(5-k%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}deg=0;for(int i=0;i<23;i++)deg|=parity(A[i])<<i;qm=(~deg)&FIRST;for(int i=0;i<22;i++){K[i]=0;for(int j=0;j<22;j++)if(i!=j&&(1^((deg>>i)&1)^((deg>>j)&1)^((A[i]>>j)&1)))K[i]|=1u<<j;}
long long idx;int c;assert(p>>idx>>c&&idx==n);vector<U>W(c),V;for(U&w:W)assert(p>>w);total+=W.size();vector<U>sym,rad;int r=decomp(sym,rad);hist[r]++;bool good=true;
if(r==20){assert(rad.size()==2);U qmask=0;for(int i=0;i<20;i++)if(q(sym[i]))qmask|=1u<<i;U basis[22]={};int rank=0;vector<U>dual;
 for(U raw:W){U w=parity(raw)?raw^ALL:raw;w&=FIRST;if(parity(w&rad[0])||parity(w&rad[1]))continue;U z=0;for(int i=0;i<20;i++)if(parity(w&sym[i]))z|=1u<<(i^1);if(parity(z&qmask)^parity((z&(z>>1))&0x55555u))continue;V.push_back(raw);dual.push_back(z);U v=w;while(v){int i=__builtin_ctz(v);if(basis[i])v^=basis[i];else{basis[i]=v;rank++;break;}}}
 if(V.size()<21||rank<20||!bitclique(dual))good=false;
}else if(r==18){
 // Coefficient radical dim4, at most one independent radical image
 // in the missing two-dimensional nondegenerate ambient complement.
 assert(rad.size()==4);U qmask=0,qr=0;int af=0;for(int i=0;i<18;i++)if(q(sym[i]))qmask|=1u<<i;for(int i=0;i<18;i+=2)af^=q(sym[i])&q(sym[i+1]);for(int i=0;i<4;i++)if(q(rad[i]))qr|=1u<<i;
 vector<pair<U,int>>base;for(U raw:W){U w=(parity(raw)?raw^ALL:raw)&FIRST,z=0;int v=0;for(int i=0;i<18;i++)if(parity(w&sym[i]))z|=1u<<(i^1);for(int i=0;i<4;i++)if(parity(w&rad[i]))v|=1<<i;base.push_back({z,v});}
 good=false;int diff=1^af;
 for(int h=0;h<16&&!good;h++){if(qr&&h!=(int)qr)continue;int qa=h?bool(qr):0;if(h&&!qa&&diff)continue;U Q=qmask;if(h){Q|=U(qa)<<18;if(qa&&diff)Q|=1u<<19;}else if(diff)Q|=3u<<18;
 vector<U>dual;for(auto[z,v]:base)if(!v||v==h){if(!h){for(U b=0;b<4;b++){U a=z|(b<<18);if(!(parity(a&Q)^parity((a&(a>>1))&0x55555u)))dual.push_back(a);}}else{U b=v?1u<<19:0;for(U a:{z|b,z|b|(1u<<18)})if(!(parity(a&Q)^parity((a&(a>>1))&0x55555u)))dual.push_back(a);}}
 if(bitclique(dual))good=true;
 }
 V=W;
}else V=W;
if(good){rem[r]++;ret+=V.size();go<<l<<"\n";o<<keep<<" "<<V.size();for(U w:V)o<<" "<<w;o<<"\n";keep++;}n++;}
cout<<"graphs "<<n<<" keep "<<keep<<" patterns "<<total<<" retained "<<ret<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";for(auto[r,c]:hist)cout<<"rank "<<r<<" graphs "<<c<<" keep "<<rem[r]<<"\n";}
