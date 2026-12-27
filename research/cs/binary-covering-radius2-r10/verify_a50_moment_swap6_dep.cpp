#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int A[50],idx[1024],sel[6],rref[10];bool in[1024];using G=array<int,11>;using T=array<int,6>;
unordered_map<unsigned,vector<T>>templ;long long dep4,dep5,flats,pruned,tries,live,sol;int best=1023;
unsigned tkey(const T&v){unsigned k=0;for(int x:v){int z=1|(x<<1);for(int i=0;i<5;i++)if(z>>i&1)k^=unsigned(z)<<(5*i);}return k;}
void init(){T v;function<void(int,int)>rec=[&](int p,int lo){if(p==6){templ[tkey(v)].push_back(v);return;}for(int x=lo;x<=16-(6-p);x++){v[p]=x;rec(p+1,x+1);}};rec(0,0);}
vector<int> bas(vector<int> L){int b[11]={};for(int x:L){while(x){int p=31-__builtin_clz((unsigned)x);if(b[p])x^=b[p];else{b[p]=x;break;}}}vector<int>V;for(int i=0;i<11;i++)if(b[i])V.push_back(b[i]);return V;}
vector<int> span(vector<int> b){vector<int>V{0};for(int x:b){int n=V.size();for(int i=0;i<n;i++)V.push_back(x^V[i]);}return V;}
G gram(T R){G G{};for(int x:R){int y=x|1024;for(int i=0;i<11;i++)if(y>>i&1)G[i]^=y;}return G;}
unsigned gramcoords(G G,vector<int>B,bool has1){ // B basis for W, four vectors
 assert(B.size()==4);int piv[4],nb=0,bb[4]={};for(int i=0;i<11;i++){int v=0;for(int j=0;j<4;j++)if(B[j]>>i&1)v|=1<<j;int z=v;while(z){int p=31-__builtin_clz((unsigned)z);if(bb[p])z^=bb[p];else{bb[p]=z;piv[nb++]=i;break;}}}assert(nb==4);
 int dual[4]={};for(int i=0;i<16;i++){int u=0;for(int j=0;j<4;j++)if(i>>j&1)u|=1<<piv[j];int c=0;for(int j=0;j<4;j++)if(__builtin_parity(u&B[j]))c|=1<<j;if(c&&!(c&(c-1)))dual[__builtin_ctz(c)]=u;}
 unsigned key=0;for(int i=0;i<4;i++)for(int j=0;j<4;j++){int z=0;for(int k=0;k<11;k++)if(dual[i]>>k&1)z^=G[k];if(__builtin_parity(z&dual[j])){int p=has1?i:i+1,q=has1?j:j+1;key|=1u<<(5*p+q);}}return key;
}
struct State{G auditG;U R;vector<int>rest,miss;bitset<1024> covered;State(U r):R(r){T t;int j=0;for(int i=0;i<50;i++)if(R>>i&1)t[j++]=A[i];auditG=gram(t);for(int i=0;i<50;i++)if(!(R>>i&1))rest.push_back(A[i]);for(int i=0;i<44;i++)for(int j=0;j<i;j++)covered.set(rest[i]^rest[j]);for(int d=1;d<1024;d++)if(!covered[d])miss.push_back(d);}
 bool remain(int x){return in[x]&&!(R>>idx[x]&1);}
 void evaluate(const T&P){assert(gram(P)==auditG);tries++;bitset<1024>c=covered;for(int x:P)for(int y:rest)c.set(x^y);for(int i=0;i<6;i++)for(int j=0;j<i;j++)c.set(P[i]^P[j]);int h=1023-c.count();if(h<best){best=h;cerr<<"best "<<h<<" trials "<<tries<<endl;}if(h<=15){cout<<h;for(int x:rest)cout<<" "<<x;for(int x:P)cout<<" "<<x;cout<<"\n";}if(!h)sol++;}
};
void testflat(State&s,int orig,vector<int>hb,const vector<T>&Ts){
 flats++;auto H=span(hb);U mem[16]={};for(int x:H)mem[x>>6]|=1ULL<<(x&63);
 vector<int>newp;for(int x:H)if(!in[x^orig])newp.push_back(x^orig);if(newp.size()<6){pruned++;return;}
 for(int d:s.miss){if(mem[d>>6]>>(d&63)&1)continue;bool ok=false;for(int x:newp)if(s.remain(x^d)){ok=true;break;}if(!ok){pruned++;return;}}
 for(const T&t:Ts){T p;bool ok=true;for(int i=0;i<6;i++){p[i]=orig^H[t[i]];if(in[p[i]]){ok=false;break;}}if(ok){live++;s.evaluate(p);}}
}
void rank5(State&s,const G&G0){vector<int>W=bas(vector<int>(G0.begin(),G0.end()));assert(W.size()==4);bool one=any_of(W.begin(),W.end(),[](int x){return x>>10;});
 int orig=0;vector<int>hb,B;if(one){int j=find_if(W.begin(),W.end(),[](int x){return x>>10;})-W.begin();int a=W[j];orig=a^1024;for(int x:W)if(x!=a)hb.push_back((x>>10)?x^a:x);B={a};B.insert(B.end(),hb.begin(),hb.end());}
 else{hb=W;B=W;}
 assert(hb.size()==(one?3:4));unsigned key=gramcoords(G0,B,one);auto it=templ.find(key);assert(it!=templ.end());const auto&Ts=it->second;auto H=span(hb);bitset<1024>used;for(int x=0;x<1024;x++)if(!used[x]){for(int y:H)used[x^y]=1;if(one){if(!x)continue;auto b=hb;b.push_back(x);testflat(s,orig,b,Ts);}else testflat(s,x,hb,Ts);}
}
void rank4(State&s,T R){int a=R[0];vector<int>B;for(int x:R)B.push_back(a^x);auto hb=bas(B);assert(hb.size()==3);auto H=span(hb);vector<int>hole;for(int x:H)if(find(R.begin(),R.end(),a^x)==R.end())hole.push_back(a^x);assert(hole.size()==2);int g=hole[0]^hole[1];int orig=hole[0];vector<int>Q;bitset<1024>use;for(int x=0;x<1024;x++)if(!use[x]){Q.push_back(x);use[x]=use[x^g]=1;}
 for(int i=1;i<512;i++)for(int j=i+1;j<512;j++){int u=Q[i],v=Q[j],w=min({u^v,u^v^g});if(w<v)continue;T P;int k=0;bool ok=true;for(int x:{u,v,u^v})for(int y:{x,x^g}){int z=y^orig;if(in[z])ok=false;P[k++]=z;}if(!ok)continue;s.evaluate(P);}
}
void process(U R,int rank){T t;for(int i=0;i<6;i++)t[i]=A[sel[i]];State s(R);if(rank==5){dep5++;rank5(s,gram(t));}else if(rank==4){dep4++;rank4(s,t);}else assert(rank==6);}
void rec(int k,int lo,int rank,U R){if(k==6){if(rank!=6)process(R,rank);return;}for(int i=lo;i<=50-(6-k);i++){sel[k]=i;if(!k){rec(k+1,i+1,1,R|1ULL<<i);continue;}int x=A[i]^A[sel[0]];while(x){int p=31-__builtin_clz((unsigned)x);if(rref[p])x^=rref[p];else{rref[p]=x;rec(k+1,i+1,rank+1,R|1ULL<<i);rref[p]=0;break;}}if(!x)rec(k+1,i+1,rank,R|1ULL<<i);}}
int main(){init();fill(idx,idx+1024,-1);for(int i=0;i<50;i++){cin>>A[i];in[A[i]]=1;idx[A[i]]=i;}rec(0,0,0,0);cerr<<"dep4 "<<dep4<<" dep5 "<<dep5<<" flats "<<flats<<" pruned "<<pruned<<" trials "<<tries<<" live "<<live<<" best "<<best<<" solution "<<sol<<endl;}
