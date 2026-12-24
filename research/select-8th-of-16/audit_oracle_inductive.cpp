// Reconstruct a lower/upper-certified subset of the published table in
// strict induction order, using only the static/extreme formulae and
// earlier certified rows. Unlike local consistency, no unresolved table
// value is used as a proof. Missing children yield UNKNOWN, not failure.
#define main old_fast_main
#include "fast_search.cpp"
#undef main
#include <numeric>
vector<uint8_t> cert;
P getp(const Rec&r){P p;p.n=r.n;p.k=r.k;copy(r.a.begin(),r.a.end(),p.a.begin());p.transpose();return p;}
int certValue(P p,int which){p=p.reduced();if(p.solved())return 0;int e=extreme(p);if(e>=0)return e;H h=hashp(p);auto it=lower_bound(oracle.begin(),oracle.end(),h,[](const Rec&a,H b){return a.h<b;});int v=-1;for(;it!=oracle.end()&&it->h==h;++it){size_t z=it-oracle.begin();if(!(cert[z]&which)||it->n!=p.n||it->k!=p.k)continue;if(equiv(p,getp(*it)))v=v<0?it->v:which==1?max(v,int(it->v)):min(v,int(it->v));}return v;}
int main(){load("oracle.bin");adaptiveIdealMasks=true;cert.resize(oracle.size());vector<int>I(oracle.size());iota(I.begin(),I.end(),0);vector<uint16_t>score(I.size());for(size_t i=0;i<I.size();i++){auto&r=oracle[i];int e=0;for(int j=0;j<r.n;j++)e+=pc(r.a[j]);score[i]=r.n*128+127-e;}stable_sort(I.begin(),I.end(),[&](int a,int b){return score[a]<score[b];});int L=0,Uu=0,K=0,wrong=0;auto start=chrono::steady_clock::now();int prev=-1;for(int id:I){auto&r=oracle[id];P p=getp(r);int v=r.v, n=p.n;if(n!=prev){cout<<"start n "<<n<<" checked "<<K<<" lower "<<L<<" upper "<<Uu<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;prev=n;}K++;int e=p.solved()?0:extreme(p);bool lo=e>=0?e>=v:staticlb(p)>=v,up=e>=0?e<=v:false;if(e<0){bool all=true;for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(!((p.a[x]|p.b[x])&bit(y))){P A=p.child(x,y).reduced(),B=p.child(y,x).reduced();if(!up){int a=certValue(A,2),b=certValue(B,2);if(a>=0&&b>=0&&max(a,b)<=v-1)up=true;}if(!lo&&all){int a=certValue(A,1),b=certValue(B,1);if(max(a,b)<v-1&&staticlb(A)<v-1&&staticlb(B)<v-1)all=false;}if(up&&(lo||!all))goto checkedrow;}lo|=all;}checkedrow:if(lo){cert[id]|=1;L++;}if(up){cert[id]|=2;Uu++;}if(K%50000==0)cout<<"checked "<<K<<" lower "<<L<<" upper "<<Uu<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
 ofstream out("oracle-inductive-cert.bin",ios::binary);out.write(reinterpret_cast<char*>(cert.data()),cert.size());cout<<"FINAL checked "<<K<<" lower independently inductive "<<L<<" upper "<<Uu<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
