// Generate smaller candidate lower bounds for arbitrary tight ideal/filter cuts.
// Targets are prioritization only; each requires independent proof, and
// downstream refutations independently check actual projection witnesses.
#define DFPN_LIBRARY
#include <set>
#include "dfpn_native.cpp"
struct Target{P p;int b;set<pair<int,int>> moves;int kind=0;};
vector<Target>T;unordered_map<H,vector<int>>Tidx;
void put(P p,int b,int id,int move,int kind){p=p.reduced();if(known(p)>b||upper(p)<=b)return;H h=mix(hashp(p)+mix(b+90));for(int i:Tidx[h])if(T[i].b==b&&equiv(T[i].p,p)){T[i].moves.emplace(id,move);T[i].kind|=kind;return;}Tidx[h].push_back(T.size());T.push_back({p,b,{{id,move}},kind});}
int main(){load("oracle.bin");loadSym();loadUpper();loadBack();loadForward();adaptiveIdealMasks=true;int id,n,k,b;while(cin>>id>>n>>k>>b){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned z;cin>>z;p.a[i]=U(z);}p.transpose();auto allowed=tightMasks(p,b);auto D=ideals(p,p.b,min(3,k-1)),Uu=ideals(p,p.a,min(3,n-k));
for(int s=1;s<=3;s++)for(int d=0;d<=s;d++){int u=s-d;if(d>=int(D.size())||u>=int(Uu.size()))continue;for(U lo:D[d])for(U hi:Uu[u]){if(lo&hi)continue;U X=0,Y=0;for(U z=lo;z;z&=z-1)if(!(p.a[low(z)]&~hi))X|=bit(low(z));for(U z=hi;z;z&=z-1)if(!(p.b[low(z)]&~lo))Y|=bit(low(z));int c=pc(X)+pc(Y),v=b-c;int nn=n-s,kk=k-d;if(table[nn][min(kk,nn+1-kk)-1]<v)continue;U S=p.full()&~(lo|hi);P Q=p.induced(S,kk);int qlo=known(Q),qup=upper(Q);if(qup<v)continue;
array<int,16> index{};int z0=0;for(U z=S;z;z&=z-1)index[low(z)]=z0++;
for(int i=0;i<n;i++)for(U z=allowed[i];z;z&=z-1){int j=low(z),move=16*i+j;U m=bit(i)|bit(j);if((m&S)==m){if(qlo!=v)continue;put(Q.child(index[i],index[j]),v-1,id,move,1);put(Q.child(index[j],index[i]),v-1,id,move,1);}else if(qlo<v){bool lock=(m&lo)==m?(m&X)!=m:(m&hi)==m?(m&Y)!=m:(m&lo)&&(m&hi)?true:(m&lo)?!(m&X):!(m&Y);if(lock)put(Q,v-1,id,move,2);}}
}}
cerr<<"case "<<id<<" cumulative targets "<<T.size()<<endl;}
for(int i=0;i<int(T.size());i++){auto&r=T[i];H compat,phi;int sl=staticlb(r.p,&compat,&phi);double pred=-1.076454-0.081455*r.p.n+1.780707*log2(double(compat));cout<<i<<' '<<r.p.n<<' '<<r.p.k<<' '<<r.b;for(int j=0;j<r.p.n;j++)cout<<' '<<r.p.a[j];cout<<' '<<r.moves.size()<<' '<<r.kind<<' '<<pred-r.b<<' '<<sl<<' '<<known(r.p);for(auto [id,m]:r.moves)cout<<' '<<id<<':'<<m/16<<':'<<m%16;cout<<'\n';}
}
