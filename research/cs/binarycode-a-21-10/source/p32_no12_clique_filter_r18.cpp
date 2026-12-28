// Rank20 singleton span: forced radical and isotropic coordinate duals.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;constexpr U ALL=(1u<<23)-1,FIRST=(1u<<22)-1;U A[23],K[22],deg,qm;int parity(U x){return __builtin_parity(x);}
int bil(U x,U y){int r=0;for(;x;x&=x-1)r^=parity(K[__builtin_ctz(x)]&y);return r;}
int q(U x){int r=parity(x&qm);for(;x;x&=x-1){int i=__builtin_ctz(x);r^=parity(K[i]&(x^(1u<<i)));}return r;}
int decomp(vector<U>&sym,vector<U>&rad){vector<U>b;for(int i=0;i<22;i++)b.push_back(1u<<i);int r=0;while(1){int i=-1,j=-1;for(int u=0;u<(int)b.size()&&i<0;u++)for(int v=u+1;v<(int)b.size();v++)if(bil(b[u],b[v])){i=u;j=v;break;}if(i<0){rad=b;return r;}U x=b[i],y=b[j];sym.push_back(x);sym.push_back(y);vector<U>next;for(int u=0;u<(int)b.size();u++)if(u!=i&&u!=j){U z=b[u];if(bil(z,y))z^=x;if(bil(z,x))z^=y;next.push_back(z);}b.swap(next);r+=2;}}
using LL=uint64_t;using Bits=vector<LL>;long long nodes=0;U sw(U v){return ((v&0x55555u)<<1)|((v&0xAAAAAu)>>1);} vector<Bits> BA;int blocks;
bool empty(const Bits&B){for(LL x:B)if(x)return false;return true;}
int first(const Bits&B){for(int i=0;i<(int)B.size();i++)if(B[i])return 64*i+__builtin_ctzll(B[i]);return -1;}
void clearb(Bits&B,int v){B[v>>6]&=~(1ull<<(v&63));}
bool cdfs(Bits P,int need){nodes++;int n=0;for(auto w:P)n+=__builtin_popcountll(w);if(n<need)return false;if(need<=1)return n>0;Bits R=P;vector<int>order,bound;int col=0;
 while(!empty(R)){col++;Bits Q=R;for(int v=first(Q);v>=0;v=first(Q)){order.push_back(v);bound.push_back(col);clearb(R,v);clearb(Q,v);for(int i=0;i<blocks;i++)Q[i]&=~BA[v][i];}}
 for(int i=order.size()-1;i>=0;i--){if(bound[i]<need)return false;int v=order[i];Bits N(blocks);for(int j=0;j<blocks;j++)N[j]=P[j]&BA[v][j];if(cdfs(N,need-1))return true;clearb(P,v);}return false;
}
bool bitclique(vector<U>&V){sort(V.begin(),V.end(),greater<U>());V.erase(unique(V.begin(),V.end()),V.end());int m=V.size();if(m<21)return false;blocks=(m+63)/64;BA.assign(m,Bits(blocks));for(int i=0;i<m;i++){U c=sw(V[i]);for(int j=i+1;j<m;j++)if(parity(c&V[j])){BA[i][j>>6]|=1ull<<(j&63);BA[j][i>>6]|=1ull<<(i&63);}}Bits P(blocks,~0ull);if(m%64)P.back()=(1ull<<(m%64))-1;bool change=true;while(change){change=false;for(int i=0;i<m;i++)if(P[i>>6]>>(i&63)&1){int d=0;for(int j=0;j<blocks;j++)d+=__builtin_popcountll(P[j]&BA[i][j]);if(d<20){clearb(P,i);change=true;}}}return cdfs(P,21);}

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
