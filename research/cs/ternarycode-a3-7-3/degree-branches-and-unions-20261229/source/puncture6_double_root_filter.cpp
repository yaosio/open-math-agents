// Exact local necessary test for low-degree branch: fixed root has seven
// neighbors, one of them (y) also exactly seven. Add all missing y-neighbors
// without adding any further root-neighbor. Reject only no-extension cases.
#include<bits/stdc++.h>
using namespace std;constexpr int N=729;int F[N][6],D[N][N],cnt[N];vector<int>ball[N],nbr[N];using B=bitset<64>;using U=uint64_t;vector<int>A,X;int need;long long nodes,cap;bool capped;
bool colorable(){int n=A.size(),c[16];fill(c,c+16,7);c[0]=1;vector<int>ad[16];for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(D[A[i]][A[j]]==2)ad[i].push_back(j),ad[j].push_back(i);function<bool(array<int,16>,deque<int>)>dfs=[&](array<int,16>m,deque<int>q){while(!q.empty()){int i=q.front();q.pop_front();for(int j:ad[i]){int z=m[j]&~m[i];if(!z)return false;if(z!=m[j]){m[j]=z;if(__builtin_popcount((unsigned)z)==1)q.push_back(j);}}}
 int k=-1,b=4,d=-1;for(int i=0;i<n;i++){int t=__builtin_popcount((unsigned)m[i]);if(t>1&&(t<b||(t==b&&(int)ad[i].size()>d)))k=i,b=t,d=ad[i].size();}if(k<0)return true;for(int z=m[k];z;z&=z-1){auto q=m;q[k]=z&-z;if(dfs(q,{k}))return true;}return false;};array<int,16>m;m.fill(7);m[0]=1;return dfs(m,{0});}
B compat[64];
bool search(B q,int l){if(++nodes>cap){capped=true;return false;}if(l==need)return colorable();if((int)q.count()<need-l)return false;for(int i=q._Find_first();i<(int)X.size();i=q._Find_next(i)){q.reset(i);int x=X[i];bool ok=true;for(int z:ball[x])if(cnt[z]>=3){ok=false;break;}if(!ok)continue;A.push_back(x);for(int z:ball[x])cnt[z]++;if(colorable()&&search(q&compat[i],l+1))return true;for(int z:ball[x])cnt[z]--;A.pop_back();if(capped)return false;}return false;}
int main(int argc,char**argv){cap=atoll(argv[1]);for(int i=0;i<N;i++){int q=i;for(int j=5;j>=0;j--)F[i][j]=q%3,q/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=0;for(int k=0;k<6;k++)d+=F[i][k]!=F[j][k];D[i][j]=d;if(d<=1)ball[i].push_back(j);if(d==2)nbr[i].push_back(j);}
 array<int,7>S;int total=0,impossible=0,unknown=0,ostar=0,viable=0;long long totalNodes=0;ofstream out("/tmp/a373-double-root-viable.txt");auto st=chrono::steady_clock::now();
 while(cin>>S[0]){for(int i=1;i<7;i++)cin>>S[i];A={0};A.insert(A.end(),S.begin(),S.end());assert(colorable());vector<int>allowed;
  for(int y:S){int deg=0;for(int x:A)deg+=D[x][y]==2;need=7-deg;if(need<0){impossible++;continue;}memset(cnt,0,sizeof cnt);for(int x:A)for(int z:ball[x])cnt[z]++;X.clear();
   for(int x:nbr[y])if(D[x][0]>=3){bool ok=true;for(int a:A)if(D[x][a]<2){ok=false;break;}if(ok)for(int z:ball[x])if(cnt[z]>=3){ok=false;break;}if(ok)X.push_back(x);}
   assert(X.size()<=60);B q;for(int i=0;i<(int)X.size();i++){q.set(i);compat[i].reset();for(int j=i+1;j<(int)X.size();j++)if(D[X[i]][X[j]]>=2)compat[i].set(j);}
   nodes=0;capped=false;bool ok=search(q,0);totalNodes+=nodes;A={0};A.insert(A.end(),S.begin(),S.end());if(ok||capped){allowed.push_back(y);if(capped)unknown++;else viable++;}else impossible++;
  }if(allowed.empty())ostar++;out<<total<<" "<<allowed.size();for(int y:allowed)out<<" "<<y;out<<"\n";total++;if(total%100==0)cout<<"stars "<<total<<" excluded "<<ostar<<" y viable "<<viable<<" impossible "<<impossible<<" unknown "<<unknown<<" nodes "<<totalNodes<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
 }cout<<"END stars "<<total<<" excluded "<<ostar<<" y viable "<<viable<<" impossible "<<impossible<<" unknown "<<unknown<<" nodes "<<totalNodes<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
