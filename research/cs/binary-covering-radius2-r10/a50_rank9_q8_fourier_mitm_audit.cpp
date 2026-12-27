#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int pc(U m){return __builtin_popcountll(m);}vector<int>elts(U a){vector<int>R;for(;a;a&=a-1)R.push_back(__builtin_ctzll(a));return R;}
U sh(U a,int v){if(v&1)a=((a&0x5555555555555555ULL)<<1)|((a>>1)&0x5555555555555555ULL);if(v&2)a=((a&0x3333333333333333ULL)<<2)|((a>>2)&0x3333333333333333ULL);if(v&4)a=((a&0x0f0f0f0f0f0f0f0fULL)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0fULL);if(v&8)a=((a&0x00ff00ff00ff00ffULL)<<8)|((a>>8)&0x00ff00ff00ff00ffULL);if(v&16)a=((a&0x0000ffff0000ffffULL)<<16)|((a>>16)&0x0000ffff0000ffffULL);if(v&32)a=(a<<32)|(a>>32);return a;}
U sum(U a,U b){U r=0;for(int x:elts(a))r|=sh(b,x);return r;}
struct Result{array<int,8>mask;bool possible;};unordered_map<string,Result>memo;long long fournodes=0,caps=0;
Result domains(array<int,8>t,array<int,8>e,array<int,8>b){
 if(t[0]<0)for(int&x:t)x=-x;string key;for(int x:t)key.push_back(x+16);for(int x:e)key.push_back(x);for(int x:b)key.push_back(x);auto it=memo.find(key);if(it!=memo.end())return it->second;
 int A[16][8],lim[16];
 for(int y=0;y<8;y++){lim[y]=e[y];for(int j=0;j<8;j++)A[y][j]=t[y^j];}
 for(int v=0;v<8;v++){int w=0;for(int j=0;j<8;j++){A[8+v][j]=__builtin_parity(v&j)?-1:1;w+=A[8+v][j]*t[j];}int cap=18-abs(w);if(w)cap=min(cap,32/abs(w));lim[8+v]=cap;}
 // Independent meet-in-middle enumeration: no recursive interval bounds, no sign reduction.
 vector<int>D[8];array<int,8>full{},out{};for(int j=0;j<8;j++)for(int x=-b[j];x<=b[j];x+=2){D[j].push_back(x);full[j]|=1<<abs(x);}
 struct Half{array<int,4>v;array<int,16>s;};vector<Half>L,R;Half h{};
 function<void(int,int,vector<Half>&)>gen=[&](int k,int base,vector<Half>&V){if(k==4){V.push_back(h);return;}int j=base+k;for(int x:D[j]){h.v[k]=x;for(int r=0;r<16;r++)h.s[r]+=A[r][j]*x;gen(k+1,base,V);for(int r=0;r<16;r++)h.s[r]-=A[r][j]*x;}};
 gen(0,0,L);gen(0,4,R);
 int row=0;double score=1e9;for(int r=0;r<16;r++){int range=0;for(int j=0;j<8;j++)range+=abs(A[r][j])*b[j];double s=double(lim[r]+1)/(range+1);if(s<score)score=s,row=r;}
 sort(R.begin(),R.end(),[&](auto&a,auto&b){return a.s[row]<b.s[row];});
 bool any=false,done=false;for(auto&a:L){int low=-lim[row]-a.s[row],high=lim[row]-a.s[row];auto i=lower_bound(R.begin(),R.end(),low,[&](Half const&x,int v){return x.s[row]<v;});
 for(;i!=R.end()&&i->s[row]<=high;i++){fournodes++;bool ok=true;for(int r=0;r<16;r++)if(abs(a.s[r]+i->s[r])>lim[r]){ok=false;break;}if(!ok)continue;
 any=true;for(int j=0;j<4;j++)out[j]|=1<<abs(a.v[j]),out[j+4]|=1<<abs(i->v[j]);if(out==full){done=true;break;}
 }if(done)break;}
 return memo[key]={out,any};

}
struct Pack{U p;array<int,8>loss;array<int,64>mag;};
int main(int argc,char**argv){int maxsh=argc>1?atoi(argv[1]):999999;ifstream in("a50-rank9-best-q8-cut.in");int id,non,nh,m,total=0,closed=0,plno=0;long long before=0,after=0;auto now=chrono::steady_clock::now();while(in>>id>>non>>nh>>m){array<int,8>sz;U T[8];for(int&x:sz)in>>x;for(int i=0;i<8;i++){T[i]=0;for(int j=0;j<sz[i];j++){int x;in>>x;T[i]|=1ULL<<x;}}if(non)continue;
 int fft[64][8];for(int u=0;u<64;u++)for(int j=0;j<8;j++){int w=0;for(int x:elts(T[j]))w+=__builtin_parity(x&u)?-1:1;fft[u][j]=w;}
 int ml=0;for(int j=1;j<8;j++)ml=max(ml,2*sz[j]);set<U>P0;for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)for(int c=b+1;c<64;c++){U p=1ULL|(1ULL<<a)|(1ULL<<b)|(1ULL<<c);if(4*sz[0]-pc(sum(T[0],p))>ml)continue;U q=p;for(int x:{a,b,c})q=min(q,sh(p,x));P0.insert(q);}
 vector<Pack>P;for(U p:P0){Pack a{p,{},{}};for(int z=0;z<8;z++)a.loss[z]=4*sz[z]-pc(sum(T[z],p));auto V=elts(p);for(int u=1;u<64;u++){int w=0;for(int x:V)w+=__builtin_parity(x&u)?-1:1;a.mag[u]=abs(w);}P.push_back(a);}
 bool live[8]={};for(int e=0;e<8;e++){array<int,8>b,sl;for(int y=0;y<8;y++){b[y]=4+(y==0)+(y==e);sl[y]=sz[y]+sz[y^e];}
 array<int,8>allowed[64];bool ok=true;for(int u=1;u<64;u++){array<int,8>t;copy(fft[u],fft[u]+8,t.begin());auto r=domains(t,sl,b);if(!r.possible){ok=false;break;}allowed[u]=r.mask;}
 int mn0=999999,mn1=999999;long long p0=0,p1=0;if(ok)for(int y=0;y<8;y++)if(b[y]==4){int n=0,k=0;for(auto&p:P){bool q=true;for(int z=0;z<8;z++)if(p.loss[z]>sl[y^z]){q=false;break;}if(!q)continue;n++;for(int u=1;u<64;u++)if(!(allowed[u][y]>>p.mag[u]&1)){q=false;break;}k+=q;}
 mn0=min(mn0,n);mn1=min(mn1,k);p0+=n;p1+=k;if(!k){ok=false;break;}}
 before+=p0;after+=p1;live[e]=ok;plno+=!ok;
 cout<<id<<" sep "<<e<<" norm "<<P.size()<<" min "<<mn0<<" "<<mn1<<" live "<<ok<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 }
 total++;closed+=none_of(live,live+8,[](bool x){return x;});if(total%100==0)cerr<<"total "<<total<<" closed "<<closed<<" placementno "<<plno<<" before "<<before<<" after "<<after<<" keys "<<memo.size()<<" nodes "<<fournodes<<" caps "<<caps<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 if(total>=maxsh)break;
 }cerr<<"FINAL total "<<total<<" closed "<<closed<<" placementno "<<plno<<" before "<<before<<" after "<<after<<" keys "<<memo.size()<<" nodes "<<fournodes<<" caps "<<caps<<endl;}
