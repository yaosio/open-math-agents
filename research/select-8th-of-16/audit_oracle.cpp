// Exhaustive independent recurrence consistency audit of the published
// exact <=12-key table. Induction: every comparison adds at least one
// relation, or exact reduction shrinks n. Lower inequality needs one
// hard outcome for every comparison; upper one comparison with both
// easy outcomes. No reliance on a hash collision as equality.
#define main old_fast_main
#include "fast_search.cpp"
#undef main
int main(int argc,char**argv){load("oracle.bin"); adaptiveIdealMasks=true;long long loOk=0,upOk=0,missing=0,wrong=0,malformed=0,checked=0;int start=argc>1?atoi(argv[1]):0, step=argc>2?atoi(argv[2]):1;auto t0=chrono::steady_clock::now();for(size_t z=start;z<oracle.size();z+=step){auto&r=oracle[z];P p;p.n=r.n;p.k=r.k;copy(r.a.begin(),r.a.end(),p.a.begin());p.transpose();int v=r.v;bool valid=p.n>=1&&p.n<=12&&p.k>=1&&p.k<=p.n;for(int i=0;i<p.n;i++){if(p.a[i]&~p.full()||p.a[i]&bit(i))valid=false;for(U a=p.a[i];a;a&=a-1)if(p.a[low(a)]&~p.a[i])valid=false;}if(!valid){malformed++;continue;}checked++;if(p.solved()||extreme(p)>=0){int e=p.solved()?0:extreme(p);if(e==v){loOk++;upOk++;}else{wrong++;cerr<<"extreme mismatch "<<z<<" expected "<<e<<" found "<<v<<'\n';}continue;}
 bool lower=true,upper=false;for(int x=0;x<p.n;x++)for(int y=x+1;y<p.n;y++)if(!((p.a[x]|p.b[x])&bit(y))){P A=p.child(x,y).reduced(),B=p.child(y,x).reduced();int a=known(A),b=known(B);if(a<0||b<0)missing++;int al=a<0?staticlb(A):a,bl=b<0?staticlb(B):b;if(max(al,bl)<v-1)lower=false;if(a>=0&&b>=0&&max(a,b)<=v-1)upper=true;if(a>=0&&b>=0&&max(a,b)<v-1){wrong++;cerr<<"lower contradiction "<<z<<" pair "<<x<<' '<<y<<" child values "<<a<<' '<<b<<" row "<<v<<'\n';}}
 loOk+=lower;upOk+=upper;if(!lower||!upper){if(checked<=1000||wrong)cerr<<"unresolved row "<<z<<" lo "<<lower<<" up "<<upper<<" n "<<p.n<<" k "<<p.k<<" v "<<v<<'\n';}if(checked%10000==0)cout<<"checked "<<checked<<" lo "<<loOk<<" up "<<upOk<<" missing child queries "<<missing<<" wrong "<<wrong<<" malformed "<<malformed<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;}
 cout<<"FINAL checked "<<checked<<" lower certified "<<loOk<<" upper certified "<<upOk<<" missing child queries "<<missing<<" contradictions "<<wrong<<" malformed "<<malformed<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
