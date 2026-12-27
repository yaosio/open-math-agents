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

struct Joint{array<array<uint32_t,8>,8>mask{};};unordered_map<string,Joint>jmemo;long long jnodes=0,jcaps=0;
Joint joint(array<int,8>t,array<int,8>e,array<int,8>b,array<int,8>mag){
 if(t[0]<0)for(int&x:t)x=-x;string key;for(int x:t)key.push_back(x+16);for(int x:e)key.push_back(x);for(int x:b)key.push_back(x);auto it=jmemo.find(key);if(it!=jmemo.end())return it->second;
 int A[16][8],lim[16];for(int y=0;y<8;y++){lim[y]=e[y];for(int j=0;j<8;j++)A[y][j]=t[y^j];}
 for(int v=0;v<8;v++){int w=0;for(int j=0;j<8;j++){A[8+v][j]=__builtin_parity(v&j)?-1:1;w+=A[8+v][j]*t[j];}int cap=18-abs(w);if(w)cap=min(cap,32/abs(w));lim[8+v]=cap;}
 vector<int>D[8];vector<int>order;for(int j=0;j<8;j++){for(int x=-b[j];x<=b[j];x+=2)if(mag[j]>>abs(x)&1)D[j].push_back(x);order.push_back(j);}
 Joint full,out;vector<pair<int,int>>pairs;for(int i=0;i<8;i++)if(b[i]==4)for(int j=i+1;j<8;j++)if(b[j]==4){pairs.push_back({i,j});for(int x:D[i])for(int y:D[j])full.mask[i][j]|=1u<<(((x+4)/2)*5+(y+4)/2);}
 // Independent MITM for joint signed coefficient pairs, with exact checks of all equations.
 struct Half{array<int,4>v;array<int,16>s;};vector<Half>L,R;Half h{};
 function<void(int,int,vector<Half>&)>gen=[&](int k,int base,vector<Half>&V){if(k==4){V.push_back(h);return;}int j=base+k;for(int x:D[j]){h.v[k]=x;for(int r=0;r<16;r++)h.s[r]+=A[r][j]*x;gen(k+1,base,V);for(int r=0;r<16;r++)h.s[r]-=A[r][j]*x;}};
 gen(0,0,L);gen(0,4,R);int row=0;double score=1e9;for(int r=0;r<16;r++){int range=0;for(int j=0;j<8;j++)range+=abs(A[r][j])*b[j];double s=double(lim[r]+1)/(range+1);if(s<score)score=s,row=r;}
 sort(R.begin(),R.end(),[&](auto&a,auto&b){return a.s[row]<b.s[row];});bool done=false;vector<pair<int,int>>pending=pairs;
 for(auto&a:L){int low=-lim[row]-a.s[row],high=lim[row]-a.s[row];auto i=lower_bound(R.begin(),R.end(),low,[&](Half const&x,int v){return x.s[row]<v;});for(;i!=R.end()&&i->s[row]<=high;i++){jnodes++;bool ok=true;for(int r=0;r<16;r++)if(abs(a.s[r]+i->s[r])>lim[r]){ok=false;break;}if(!ok)continue;
 int v[8];for(int j=0;j<4;j++)v[j]=a.v[j],v[j+4]=i->v[j];for(auto[x,y]:pending){int f=v[x],g=v[y];out.mask[x][y]|=(1u<<(((f+4)/2)*5+(g+4)/2))|(1u<<(((-f+4)/2)*5+(-g+4)/2));}
 pending.erase(remove_if(pending.begin(),pending.end(),[&](auto ij){auto[x,y]=ij;return out.mask[x][y]==full.mask[x][y];}),pending.end());if(pending.empty()){done=true;break;}
 }if(done)break;}
 return jmemo[key]=out;

}

vector<pair<int,uint32_t>>jc[8][8];
struct Pack{U P,D;array<U,8>S{};array<int,8>loss{};bool canon;array<int,64>mag{};array<int8_t,64>coef{};};
vector<Pack>packs;U T[8],td[8],X[8],forced[8];int sz[8],bs[8],sl[8],idx[8],extra[2],ne,req[8][8],id;long long nodes,leaves,extraNodes;bool caphit;long long CAP=100000;
bool inner(){
 for(int d=0;d<8;d++){U M=td[d];int un=0;for(int y=0;y<8;y++){int z=y^d;if(y>z)continue;int ay=pc(X[y]),az=pc(X[z]);if(d){M|=sum(X[y],X[z]);un+=bs[y]*bs[z]-ay*az;}else{M|=sum(X[y],X[y]);un+=bs[y]*(bs[y]-1)/2-ay*(ay-1)/2;}}
 if(pc(M)+un<64)return false;}return true;
}
bool checkCross(bool force){
 U cover[8]={};int raw[8]={};bool done[8];fill(done,done+8,true);for(int y=0;y<8;y++)for(int z=0;z<8;z++)if(sz[z]){int w=y^z;U B=X[w];cover[y]|=sum(T[z],B);raw[y]+=sz[z]*pc(B);if(bs[w]==4&&idx[w]<0)done[y]=false;}
 for(int y=0;y<8;y++)if(raw[y]-pc(cover[y])>sl[y])return false;
 if(!force)return true;
 fill(forced,forced+8,0);for(int e=0;e<ne;e++)forced[extra[e]]=X[extra[e]];
 for(int y=0;y<8;y++)if(done[y]){
  U H=~cover[y];int count=0,k=-1,z0=-1;for(int j=0;j<ne;j++){int w=extra[j],z=y^w;if(sz[z]){count+=sz[z];k=w;z0=z;}}
  if(!count&&H)return false;
  if(count==1){int v=__builtin_ctzll(T[z0]);forced[k]|=sh(H,v);}
 }
 for(int e=0;e<ne;e++){int x=extra[e];if(pc(forced[x])>bs[x])return false;X[x]=forced[x];}
 return checkCross(false);
}
bool compat(int y,int a,int z,int b){
 const auto&P=packs[a];const auto&Q=packs[b];if(y<z){for(auto[u,m]:jc[y][z])if(!(m>>(((P.coef[u]+4)/2)*5+(Q.coef[u]+4)/2)&1))return false;}else{for(auto[u,m]:jc[z][y])if(!(m>>(((Q.coef[u]+4)/2)*5+(P.coef[u]+4)/2)&1))return false;}for(int v=0;v<8;v++){int i=v^y,j=v^z;if(P.loss[i]+Q.loss[j]+pc(P.S[i]&Q.S[j])>sl[v])return false;}
 return pc(sum(P.P,Q.P))>=req[y][z];
}
bool exact(){
 for(int y=0;y<8;y++){U r=0;for(int z=0;z<8;z++)r|=sum(T[z],X[y^z]);if(r!=~0ULL)return false;}
 for(int d=0;d<8;d++){U M=td[d];for(int y=0;y<8;y++)if(y<=(y^d))M|=sum(X[y],X[y^d]);if(M!=~0ULL)return false;}
 cout<<"WITNESS "<<id<<" ";for(int i=0;i<8;i++)for(int x:elts(T[i]))cout<<64*i+x<<" ";for(int i=0;i<8;i++)for(int x:elts(X[i]))cout<<512+64*i+x<<" ";cout<<endl;return true;
}
bool fillExtra(){
 if(++extraNodes>CAP){caphit=true;return false;}if(!checkCross(false)||!inner())return false;
 int best=999;vector<pair<int,int>>opts;
 for(int y=0;y<8;y++){U M=0;for(int z=0;z<8;z++)M|=sum(T[z],X[y^z]);for(int h:elts(~M)){
  vector<pair<int,int>>R;for(int j=0;j<ne;j++){int w=extra[j];if(pc(X[w])>=bs[w])continue;for(int t:elts(T[y^w])){int p=t^h;if(!(X[w]>>p&1))R.push_back({w,p});}}
  if(R.empty())return false;if((int)R.size()<best){best=R.size();opts=move(R);}if(best==1)break;
 }}
 if(best==999){int w=-1;for(int j=0;j<ne;j++)if(pc(X[extra[j]])<bs[extra[j]])w=extra[j];if(w<0)return exact();for(int p=0;p<64;p++)if(!(X[w]>>p&1))opts.push_back({w,p});}
 for(auto[w,p]:opts){X[w]|=1ULL<<p;if(fillExtra())return true;X[w]^=1ULL<<p;if(caphit)return false;}return false;
}
bool dfs(vector<vector<int>> const&D){
 if(++nodes>CAP){caphit=true;return false;}U old[2]={};for(int e=0;e<ne;e++)old[e]=X[extra[e]];if(!checkCross(true)||!inner()){for(int e=0;e<ne;e++)X[extra[e]]=old[e];return false;}
 int best=-1;for(int v=0;v<8;v++)if(bs[v]==4&&idx[v]<0){if(D[v].empty()){for(int e=0;e<ne;e++)X[extra[e]]=old[e];return false;}if(best<0||D[v].size()<D[best].size())best=v;}
 if(best<0){leaves++;bool r=fillExtra();for(int e=0;e<ne;e++)X[extra[e]]=old[e];return r;}
 auto order=D[best];reverse(order.begin(),order.end());for(int j:order){idx[best]=j;X[best]=packs[j].P;auto Q=D;bool ok=true;
  for(int v=0;v<8;v++)if(bs[v]==4&&idx[v]<0){auto&Z=Q[v];Z.erase(remove_if(Z.begin(),Z.end(),[&](int l){return !compat(best,j,v,l);}),Z.end());if(Z.empty()){ok=false;break;}}
  if(ok&&dfs(Q)){return true;}idx[best]=-1;X[best]=0;if(caphit)break;
 }
 for(int e=0;e<ne;e++)X[extra[e]]=old[e];return false;
}
int main(int argc,char**argv){int maxsh=argc>1?atoi(argv[1]):10;if(argc>2)CAP=atoll(argv[2]);unordered_map<int,int>live;{ifstream file("a50-rank9-q8-fourier.log");string l;while(getline(file,l)){istringstream q(l);int id,e,n,a,b,k;string s;q>>id>>s>>e>>s>>n>>s>>a>>b>>s>>k;if(q&&k)live[id]|=1<<e;}}ifstream in("a50-rank9-best-q8-cut.in");int non,nh,m,total=0;auto now=chrono::steady_clock::now();while(in>>id>>non>>nh>>m){for(int&x:sz)in>>x;for(int i=0;i<8;i++){T[i]=0;for(int j=0;j<sz[i];j++){int x;in>>x;T[i]|=1ULL<<x;}}if(non||!live.count(id))continue;
 for(int d=0;d<8;d++){td[d]=0;for(int y=0;y<8;y++)td[d]|=sum(T[y],T[y^d]);}
 int fft[64][8];for(int u=0;u<64;u++)for(int j=0;j<8;j++){int w=0;for(int x:elts(T[j]))w+=__builtin_parity(x&u)?-1:1;fft[u][j]=w;}
 int ml=0;for(int i=1;i<8;i++)ml=max(ml,2*sz[i]);set<U>P0;for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)for(int c=b+1;c<64;c++){U p=1ULL|(1ULL<<a)|(1ULL<<b)|(1ULL<<c);if(4*sz[0]-pc(sum(T[0],p))>ml)continue;U q=p;for(int x:{a,b,c})q=min(q,sh(p,x));P0.insert(q);}
 vector<Pack>norm;for(U p:P0){Pack a{p,sum(p,p),{},{},true,{},{}};auto V=elts(p);for(int u=1;u<64;u++){int w=0;for(int x:V)w+=__builtin_parity(u&x)?-1:1;a.mag[u]=abs(w);a.coef[u]=w;}for(int z=0;z<8;z++)a.S[z]=sum(T[z],p),a.loss[z]=4*sz[z]-pc(a.S[z]);norm.push_back(a);}

 for(int e=0;e<8;e++)if((live[id]>>e&1)&&!(id==19482&&(e==6||e==7))){for(int y=0;y<8;y++){bs[y]=4+(y==0)+(y==e);sl[y]=0;for(int z=0;z<8;z++)sl[y]+=sz[z]*((y^z)==0)+sz[z]*((y^z)==e);idx[y]=-1;X[y]=0;}
 ne=e?2:1;extra[0]=0;extra[1]=e;
 for(int y=0;y<8;y++)for(int z=0;z<8;z++){int d=y^z,v=64-pc(td[d]);for(int a=0;a<8;a++)if(a<(a^d)&&a!=y&&a!=z)v-=bs[a]*bs[a^d];req[y][z]=v;}
 array<int,8>allowed[64];array<int,8>bb,ss;for(int y=0;y<8;y++)bb[y]=bs[y],ss[y]=sl[y];bool fpass=true;
 for(int u=1;u<64;u++){array<int,8>t;copy(fft[u],fft[u]+8,t.begin());auto r=domains(t,ss,bb);if(!r.possible){fpass=false;break;}allowed[u]=r.mask;}
 if(!fpass){cout<<id<<" sep "<<e<<" result FOURIERNO"<<endl;continue;}
 for(int y=0;y<8;y++)for(int z=0;z<8;z++)jc[y][z].clear();
 for(int u=1;u<64;u++){array<int,8>t;copy(fft[u],fft[u]+8,t.begin());auto r=joint(t,ss,bb,allowed[u]);for(int y=0;y<8;y++)if(bs[y]==4)for(int z=y+1;z<8;z++)if(bs[z]==4){uint32_t full=0;for(int a=-4;a<=4;a+=2)if(allowed[u][y]>>abs(a)&1)for(int b=-4;b<=4;b+=2)if(allowed[u][z]>>abs(b)&1)full|=1u<<(((a+4)/2)*5+(b+4)/2);if(r.mask[y][z]!=full)jc[y][z].push_back({u,r.mask[y][z]});}}
 for(int y=0;y<8;y++)for(int z=0;z<8;z++)sort(jc[y][z].begin(),jc[y][z].end(),[](auto a,auto b){return __builtin_popcount(a.second)<__builtin_popcount(b.second);});
 packs.clear();vector<vector<int>>D(8);int root=-1,mins=999999,counts[8]={};
 for(auto&p:norm){vector<int>eligible;for(int y=0;y<8;y++)if(bs[y]==4){bool ok=true;for(int z=0;z<8;z++)if(p.loss[z]>sl[y^z]){ok=false;break;}if(ok)for(int u=1;u<64;u++)if(!(allowed[u][y]>>p.mag[u]&1)){ok=false;break;}if(ok)eligible.push_back(y),counts[y]++;}
  if(eligible.empty())continue;set<U>seen;for(int x=0;x<64;x++){U P=sh(p.P,x);if(!seen.insert(P).second)continue;
   Pack a=p;a.P=P;a.canon=P==p.P;for(int z=0;z<8;z++)a.S[z]=sh(p.S[z],x);for(int u=1;u<64;u++)if(__builtin_parity(u&x))a.coef[u]=-a.coef[u];for(int y:eligible)D[y].push_back(packs.size());packs.push_back(a);
  }
 }
 for(int y=0;y<8;y++)if(bs[y]==4&&counts[y]<=mins)mins=counts[y],root=y;

 bool found=false;nodes=leaves=extraNodes=0;caphit=false;auto tt=chrono::steady_clock::now();
 for(int j:D[root])if(packs[j].canon){idx[root]=j;X[root]=packs[j].P;auto Q=D;bool ok=true;for(int v=0;v<8;v++)if(bs[v]==4&&v!=root){auto&R=Q[v];R.erase(remove_if(R.begin(),R.end(),[&](int l){return !compat(root,j,v,l);}),R.end());if(R.empty()){ok=false;break;}}
 if(ok&&dfs(Q)){found=true;break;}idx[root]=-1;X[root]=0;for(int j=0;j<ne;j++)X[extra[j]]=0;if(caphit)break;}
 cout<<id<<" sep "<<e<<" norm "<<P0.size()<<" dom "<<mins<<" result "<<(found?"LIVE":caphit?"CAP":"NO")<<" nodes "<<nodes<<" leaves "<<leaves<<" extra "<<extraNodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-tt).count()<<endl;
 if(found)return 0;
 }if(++total>=maxsh)break;
 }cerr<<"total "<<total<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;}
