#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
U P[5],coset[5][8],loc[64],by[40],need,goal;int cidx[5][64];vector<int>S;long long nodes,limit=10000000,pr[5];int maxdepth;
int pc(U x){return __builtin_popcountll(x);}
bool dfs(U cov,U allowed,U D,int left){nodes++;if(nodes>limit)return false;maxdepth=max(maxdepth,(int)S.size());int req=pc(need&~D);
 if(req>left*(int)S.size()+left*(left-1)/2){pr[0]++;return false;}
 if((cov&goal)==goal&&!req){cout<<"WITNESS ";for(int x:S)cout<<x<<" ";cout<<endl;return true;}
 if(!left)return false;for(int i=0;i<5;i++){int n=pc(((goal&~cov)>>(8*i))&255);if(n>left){pr[1]++;return false;}if(n==left)for(int j=0;j<8;j++)if((cov>>(8*i+j)&1)||!(goal>>(8*i+j)&1))allowed&=~coset[i][j];}
 if(pc(allowed)<left){pr[1]++;return false;}
 if(S.size()>=4){vector<int>G;for(U x=allowed;x;x&=x-1){int p=__builtin_ctzll(x);U z=0;for(int a:S)z|=1ULL<<(a^p);G.push_back(pc(z&need&~D));}
 sort(G.rbegin(),G.rend());int cap=left*(left-1)/2;for(int i=0;i<left;i++)cap+=G[i];if(cap<req){pr[2]++;return false;}}
 if(S.size()>=5)for(U z=need&~D;z;z&=z-1){int d=__builtin_ctzll(z);bool ok=false;for(int a:S)if(allowed>>(a^d)&1){ok=true;break;}if(!ok)for(U x=allowed;x;x&=x-1)if(allowed>>(__builtin_ctzll(x)^d)&1){ok=true;break;}if(!ok){pr[3]++;return false;}}
 if((cov&goal)==goal){
  int d=__builtin_ctzll(need&~D);U C=0;for(int a:S)C|=1ULL<<(a^d);C&=allowed;
  for(U z=C;z;z&=z-1){int p=__builtin_ctzll(z);U v=D;for(int a:S)v|=1ULL<<(a^p);S.push_back(p);if(dfs(cov|loc[p],allowed&~(1ULL<<p),v,left-1))return true;S.pop_back();}
  if(left>=2)for(U z=allowed;z;z&=z-1){int p=__builtin_ctzll(z),q=p^d;if(p>=q||!(allowed>>q&1))continue;U v=D|1ULL<<d;for(int a:S)v|=(1ULL<<(a^p))|(1ULL<<(a^q));S.push_back(p);S.push_back(q);if(dfs(cov|loc[p]|loc[q],allowed&~((1ULL<<p)|(1ULL<<q)),v,left-2))return true;S.pop_back();S.pop_back();}
  return false;
 }
 U cand=0;int best=999;for(int j=0;j<40;j++)if((goal>>j&1)&&!(cov>>j&1)){U C=allowed&by[j];if(pc(C)<best){best=pc(C);cand=C;if(!best)break;}}
 if(!cand){pr[4]++;return false;}
 vector<pair<int,int>>L;for(U z=cand;z;z&=z-1){int p=__builtin_ctzll(z);U v=0;for(int a:S)v|=1ULL<<(a^p);L.emplace_back(-pc(loc[p]&~cov)*8-pc(v&need&~D),p);}sort(L.begin(),L.end());
 for(auto [v,p]:L){allowed&=~(1ULL<<p);U D1=D;for(int a:S)D1|=1ULL<<(a^p);S.push_back(p);if(dfs(cov|loc[p],allowed,D1,left-1))return true;S.pop_back();if(nodes>limit)return false;}
 return false;
}
int main(int argc,char**argv){limit=atoll(argv[1]);ifstream f(argv[2]);string s;int id=0;
 P[0]=255;P[1]=0;P[2]=0;for(int x=0;x<8;x++){P[1]|=1ULL<<(8*x);P[2]|=1ULL<<(9*x);}
 while(getline(f,s)){if(s.rfind("CLASS",0)!=0)continue;f>>P[3]>>P[4];getline(f,s);fill(loc,loc+64,0);need=~(P[0]|P[1]|P[2]|P[3]|P[4]);assert(pc(need)==28);
 for(int i=0;i<5;i++){U used=0;int c=0;for(int x=0;x<64;x++)if(!(used>>x&1)){U m=0;for(U z=P[i];z;z&=z-1)m|=1ULL<<(x^__builtin_ctzll(z));coset[i][c]=m;by[8*i+c]=m;used|=m;for(U z=m;z;z&=z-1){int p=__builtin_ctzll(z);cidx[i][p]=c;loc[p]|=1ULL<<(8*i+c);}c++;}assert(c==8);}
 long long all=0;int survivors=0,capped=0;
 for(int f=2;f<5;f++){int a=f==2?3:2,b=9-f-a; // remaining two linear planes; indices sum 2+3+4=9
 for(int x=0;x<8;x++)for(int y=0;y<8;y++){goal=((1ULL<<40)-1)^(1ULL<<(8*a+x))^(1ULL<<(8*b+y));nodes=0;maxdepth=0;fill(pr,pr+5,0);S={0};bool ok=dfs(loc[0],~1ULL,0,8);all+=nodes;capped+=(nodes>limit);survivors+=ok;if(ok)cout<<"class "<<id<<" full "<<f<<" omitted "<<x<<","<<y<<endl;}}
 cerr<<"class "<<id++<<" nodes "<<all<<" capped "<<capped<<" found "<<survivors<<endl;
 }}
