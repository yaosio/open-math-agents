#include <bits/stdc++.h>
using namespace std;using U=uint32_t;int R,K,rep,Q[24],n[24],slack[32];vector<pair<int,int>> pairs[32];vector<int>H,L,F,freeidx,gorder;vector<U>M;long long patterns=0,localpass=0,globalpass=0,signtest=0;map<pair<int,int>,long long>hist;vector<U> goodpat;
bool local(int*gweights,int g){int tot=0;uint64_t bits=1;for(auto [i,j]:pairs[g]){int w=gweights[i]*gweights[j];tot+=w;bits|=bits<<w;}for(int x=max(0,(tot-slack[g]+1)/2);x<=(tot+slack[g])/2;x++)if(bits>>x&1ULL)return true;return false;}
int main(int argc,char**argv){R=atoi(argv[1]);K=3*R-50;int r=atoi(argv[2]);for(int z=0;z<=r;z++){cin>>rep;for(int i=0;i<R;i++)cin>>Q[i];fill(n,n+R,3);for(int j=0;j<K;j++){int x;cin>>x;n[find(Q,Q+R,x)-Q]=2;}}for(int i=0;i<R;i++)(n[i]==3?H:L).push_back(i);for(int i=0;i<R;i++)for(int j=0;j<i;j++){int g=Q[i]^Q[j];pairs[g].push_back({i,j});slack[g]+=n[i]*n[j];}for(int g=1;g<32;g++)slack[g]-=32,gorder.push_back(g);sort(gorder.begin(),gorder.end(),[](int a,int b){return slack[a]<slack[b];});
 U span=1;F.push_back(0);for(int i=1;i<R;i++){int x=Q[i]^Q[0];if(span>>x&1u)continue;U s=span;for(U z=span;z;z&=z-1)s|=1u<<(__builtin_ctz(z)^x);span=s;F.push_back(i);}U fixed=0;for(int i:F)fixed|=1u<<i;for(int i=0;i<R;i++)if(!(fixed>>i&1u))freeidx.push_back(i);assert(freeidx.size()==size_t(R-6));for(int a=0;a<(1<<(R-6));a++){U m=0;for(int j=0;j<R-6;j++)if(a>>j&1)m|=1u<<freeidx[j];M.push_back(m);}
 auto t=chrono::steady_clock::now();for(U p=0;p<1u<<R;p++){
  int h=0,l=0,W[24];U zero=0;for(int i=0;i<R;i++)if(n[i]==3){W[i]=(p>>i&1u)?3:1;h+=W[i]==3;}else{W[i]=(p>>i&1u)?2:0;l+=W[i]==2;if(!W[i])zero|=1u<<i;}
  int Ein=3*(R-K)+K-31;int V=R-K+8*h+4*l;if(V<50-2-2*Ein||V>50-2+2*Ein)continue;
  int target=(7*(R-K)+15*K+30)/31;if(h+l<target)continue;++patterns;
  bool ok=true;for(int g:gorder)if(!local(W,g)){ok=false;break;}if(!ok)continue;++localpass;
  for(U m:M){if(m&zero)continue;++signtest;bool yes=true;for(int g:gorder){int d=0;for(auto [i,j]:pairs[g])d+=(((m>>i)^(m>>j))&1u?-1:1)*W[i]*W[j];if(abs(d)>slack[g]){yes=false;break;}}if(yes){++globalpass;hist[{h,l}]++;goodpat.push_back(p);break;}}
 }
 cerr<<"patterns "<<patterns<<" localpass "<<localpass<<" globalpass "<<globalpass<<" signtests "<<signtest<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;for(auto [h,n]:hist)cerr<<h.first<<","<<h.second<<": "<<n<<endl;
 for(U p:goodpat)cout<<p<<"\n";
}
