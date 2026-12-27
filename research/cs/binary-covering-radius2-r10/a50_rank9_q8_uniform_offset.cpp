#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int pc(U m){return __builtin_popcountll(m);}vector<int>elts(U a){vector<int>R;for(;a;a&=a-1)R.push_back(__builtin_ctzll(a));return R;}
U sh(U a,int v){if(v&1)a=((a&0x5555555555555555ULL)<<1)|((a>>1)&0x5555555555555555ULL);if(v&2)a=((a&0x3333333333333333ULL)<<2)|((a>>2)&0x3333333333333333ULL);if(v&4)a=((a&0x0f0f0f0f0f0f0f0fULL)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0fULL);if(v&8)a=((a&0x00ff00ff00ff00ffULL)<<8)|((a>>8)&0x00ff00ff00ff00ffULL);if(v&16)a=((a&0x0000ffff0000ffffULL)<<16)|((a>>16)&0x0000ffff0000ffffULL);if(v&32)a=(a<<32)|(a>>32);return a;}
U sum(U a,U b){U r=0;for(int x:elts(a))r|=sh(b,x);return r;}
struct Pack{U P,D;array<U,8>S{};array<int,8>loss{};bool canon;};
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
 const auto&P=packs[a];const auto&Q=packs[b];for(int v=0;v<8;v++){int i=v^y,j=v^z;if(P.loss[i]+Q.loss[j]+pc(P.S[i]&Q.S[j])>sl[v])return false;}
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
 for(int j:D[best]){idx[best]=j;X[best]=packs[j].P;auto Q=D;bool ok=true;
  for(int v=0;v<8;v++)if(bs[v]==4&&idx[v]<0){auto&Z=Q[v];Z.erase(remove_if(Z.begin(),Z.end(),[&](int l){return !compat(best,j,v,l);}),Z.end());if(Z.empty()){ok=false;break;}}
  if(ok&&dfs(Q)){return true;}idx[best]=-1;X[best]=0;if(caphit)break;
 }
 for(int e=0;e<ne;e++)X[extra[e]]=old[e];return false;
}
int main(int argc,char**argv){int maxsh=argc>1?atoi(argv[1]):10;if(argc>2)CAP=atoll(argv[2]);ifstream in("a50-rank9-best-q8-cut.in");int non,nh,m,total=0;auto now=chrono::steady_clock::now();while(in>>id>>non>>nh>>m){for(int&x:sz)in>>x;for(int i=0;i<8;i++){T[i]=0;for(int j=0;j<sz[i];j++){int x;in>>x;T[i]|=1ULL<<x;}}if(non)continue;
 for(int d=0;d<8;d++){td[d]=0;for(int y=0;y<8;y++)td[d]|=sum(T[y],T[y^d]);}
 int ml=0;for(int i=1;i<8;i++)ml=max(ml,2*sz[i]);set<U>P0;for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)for(int c=b+1;c<64;c++){U p=1ULL|(1ULL<<a)|(1ULL<<b)|(1ULL<<c);if(4*sz[0]-pc(sum(T[0],p))>ml)continue;U q=p;for(int x:{a,b,c})q=min(q,sh(p,x));P0.insert(q);}
 packs.clear();for(U p:P0){set<U>shifted;for(int x=0;x<64;x++)shifted.insert(sh(p,x));for(U q:shifted){Pack a{q,sum(q,q),{},{},q==p};for(int z=0;z<8;z++)a.S[z]=sum(T[z],q),a.loss[z]=4*sz[z]-pc(a.S[z]);packs.push_back(a);}}
 for(int e=0;e<8;e++){for(int y=0;y<8;y++){bs[y]=4+(y==0)+(y==e);sl[y]=0;for(int z=0;z<8;z++)sl[y]+=sz[z]*((y^z)==0)+sz[z]*((y^z)==e);idx[y]=-1;X[y]=0;}
 ne=e?2:1;extra[0]=0;extra[1]=e;
 for(int y=0;y<8;y++)for(int z=0;z<8;z++){int d=y^z,v=64-pc(td[d]);for(int a=0;a<8;a++)if(a<(a^d)&&a!=y&&a!=z)v-=bs[a]*bs[a^d];req[y][z]=v;}
 vector<vector<int>>D(8);int root=-1,mins=999999;for(int y=0;y<8;y++)if(bs[y]==4){int n=0;for(int j=0;j<(int)packs.size();j++){bool ok=true;for(int z=0;z<8;z++)if(packs[j].loss[z]>sl[y^z]){ok=false;break;}if(ok){D[y].push_back(j);n+=packs[j].canon;}}if(n<mins)mins=n,root=y;}
 bool found=false;nodes=leaves=extraNodes=0;caphit=false;auto tt=chrono::steady_clock::now();
 for(int j:D[root])if(packs[j].canon){idx[root]=j;X[root]=packs[j].P;auto Q=D;bool ok=true;for(int v=0;v<8;v++)if(bs[v]==4&&v!=root){auto&R=Q[v];R.erase(remove_if(R.begin(),R.end(),[&](int l){return !compat(root,j,v,l);}),R.end());if(R.empty()){ok=false;break;}}
 if(ok&&dfs(Q)){found=true;break;}idx[root]=-1;X[root]=0;for(int j=0;j<ne;j++)X[extra[j]]=0;if(caphit)break;}
 cout<<id<<" sep "<<e<<" norm "<<P0.size()<<" dom "<<mins<<" result "<<(found?"LIVE":caphit?"CAP":"NO")<<" nodes "<<nodes<<" leaves "<<leaves<<" extra "<<extraNodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-tt).count()<<endl;
 if(found)return 0;
 }if(++total>=maxsh)break;
 }cerr<<"total "<<total<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;}
