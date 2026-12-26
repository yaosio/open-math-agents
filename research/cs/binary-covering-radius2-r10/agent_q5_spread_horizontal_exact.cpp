#include <bits/stdc++.h>
using namespace std;using U=uint32_t;int Q[18],n[18],slack[32];vector<pair<int,int>> pairs[32];vector<int>H,F,freeidx;vector<int>gorder;U affine[64];long long vertN=0,signN=0,validSignN=0,combN=0,validV=0,validComb=0;map<int,long long>hist;
vector<U>M;U nvmask;int normalize(U m){for(U v:affine)if(!((v^m)&nvmask))return m^v;assert(false);return 0;}
void examine(U V){
 int loss[32]={};for(U a=V;a;a&=a-1)for(U b=a&(a-1);b;b&=b-1)loss[Q[__builtin_ctz(a)]^Q[__builtin_ctz(b)]]+=5;
 for(int g=1;g<32;g++)if(loss[g]>slack[g])return;++vertN;
 int W[18];U nonvert=0;for(int i=0;i<18;i++){if(n[i]==2)W[i]=2;else if(V>>i&1u)W[i]=3;else W[i]=1,nonvert|=1u<<i;}
 vector<array<int,32>>D;vector<U>good;unordered_set<U>G;
 for(U m:M){++signN;array<int,32>d{};bool ok=true;for(int g:gorder){int s=0;for(auto [i,j]:pairs[g])s+=((m>>i^m>>j)&1u?-1:1)*W[i]*W[j];if(abs(s)>slack[g]){ok=false;break;}d[g]=s;}if(ok){good.push_back(m);D.push_back(d);G.insert(m);++validSignN;}}
 if(!good.size())return;++validV;hist[good.size()]++;
 // Sign bits for nonvertical triangles equal 1 + centroid bit; for
 // vertical shapes sign bits equal centroid bit. Normalize after XOR.
 U nv=normalize(nonvert);
 for(int a=0;a<(int)good.size();a++)for(int b=a;b<(int)good.size();b++){
  ++combN;U m3=good[a]^good[b]^nv;if(!G.count(m3))continue;
  U raw=(good[a]^good[b]^nonvert);U art=raw^m3;int j=find(good.begin(),good.end(),m3)-good.begin();assert(j<(int)good.size());
  bool ok=true;for(int g=1;g<32&&ok;g++){int d1=D[a][g],d2=D[b][g],d3=D[j][g];auto e=pairs[g][0];if(((art>>e.first)^(art>>e.second))&1u)d3=-d3;
   for(int h=0;h<4;h++){int s=slack[g]+((h&1)?-d1:d1)+((h&2)?-d2:d2)+((__builtin_popcount((unsigned)h)&1)?-d3:d3);if(s<0){ok=false;break;}}
  }if(ok){++validComb;if(validComb<=3){cout<<"FOUND horizontal "<<V<<" "<<(good[a]^nonvert)<<" "<<(good[b]^nonvert)<<" goodSigns "<<good.size()<<endl;}}
 }
}
int main(int argc,char**argv){int r=atoi(argv[1]);for(int z=0;z<=r;z++){for(int&i:Q)cin>>i;fill(n,n+18,3);for(int j=0;j<4;j++){int x;cin>>x;n[find(Q,Q+18,x)-Q]=2;}}for(int i=0;i<18;i++)if(n[i]==3)H.push_back(i);for(int i=0;i<18;i++)for(int j=0;j<i;j++){int g=Q[i]^Q[j];pairs[g].push_back({i,j});slack[g]+=n[i]*n[j];}for(int g=1;g<32;g++)slack[g]-=32,gorder.push_back(g);sort(gorder.begin(),gorder.end(),[](int a,int b){return slack[a]<slack[b];});
 U span=1;F.push_back(0);for(int i=1;i<18;i++){int x=Q[i]^Q[0];if(span>>x&1u)continue;U s=span;for(U z=span;z;z&=z-1)s|=1u<<(__builtin_ctz(z)^x);span=s;F.push_back(i);}assert(F.size()==6);nvmask=0;for(int i:F)nvmask|=1u<<i;for(int i=0;i<18;i++)if(!(nvmask>>i&1u))freeidx.push_back(i);assert(freeidx.size()==12);
 for(int a=0;a<64;a++){U v=0;for(int i=0;i<18;i++)if(__builtin_parity(a&(Q[i]|32)))v|=1u<<i;affine[a]=v;}
 for(int a=0;a<4096;a++){U m=0;for(int j=0;j<12;j++)if(a>>j&1)m|=1u<<freeidx[j];M.push_back(m);}
 auto t=chrono::steady_clock::now();for(U v=1;v<1u<<14;v++)if(__builtin_popcount(v)<=6){U V=0;for(int i=0;i<14;i++)if(v>>i&1u)V|=1u<<H[i];examine(V);}
 cout<<"vert "<<vertN<<" signs "<<signN<<" validV "<<validV<<" validSigns "<<validSignN<<" signpairs "<<combN<<" validHorizontal "<<validComb<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 for(auto [h,n]:hist)cout<<"signcount "<<h<<" vertcount "<<n<<endl;
}
