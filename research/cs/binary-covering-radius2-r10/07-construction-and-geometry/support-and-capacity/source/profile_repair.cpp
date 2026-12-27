#include<bits/stdc++.h>
using namespace std;using ll=long long;using ull=unsigned long long;
int main(int argc,char**argv){if(argc<4)return 1;ifstream f(argv[1]);int n;f>>n;int q[16],sz[16],cap[16];for(int i=0;i<n;i++)f>>q[i];for(int i=0;i<n;i++)f>>sz[i];ll limit=atoll(argv[2]);mt19937_64 R(atoll(argv[3]));int x[50],fiber[50],start[16],cnt[1024]={},idx[1024],num=0;bool fixed[50]={},used[1024]={};vector<int>holes;for(int a=1;a<1024;a++)idx[a]=holes.size(),holes.push_back(a);
 auto addcnt=[&](int g){if(!cnt[g]++ &&g){int i=idx[g],h=holes.back();holes[i]=h;idx[h]=i;holes.pop_back();idx[g]=-1;}};
 auto remcnt=[&](int g){if(!--cnt[g]&&g){idx[g]=holes.size();holes.push_back(g);}};
 int z=0;for(int i=0;i<n;i++){start[i]=z;for(int k=0;k<sz[i];k++){int b=(q[i]<<6)|(R()%64);if(k==0&&(q[i]==0||q[i]==1||q[i]==2||q[i]==4||q[i]==8)){b=q[i]<<6;fixed[z]=true;}while(used[b])b=(q[i]<<6)|(R()%64);x[z]=b;fiber[z]=i;used[b]=1;z++;}}assert(z==50);
 for(int i=0;i<50;i++)for(int j=i+1;j<50;j++)addcnt(x[i]^x[j]);
 int best=1024;ll last=0;vector<int>save;auto t=chrono::steady_clock::now();
 auto apply=[&](int i,int a){int old=x[i];for(int j=0;j<50;j++)if(j!=i)remcnt(old^x[j]);used[old]=0;x[i]=a;used[a]=1;for(int j=0;j<50;j++)if(j!=i)addcnt(a^x[j]);};
 int oldmask[1024]={},newmask[1024]={};int tabu[1024]={};
 for(ll it=0;it<limit;it++){
  int H=holes.size();if(H<best){best=H;last=it;cerr<<it<<" holes "<<H<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";ofstream fout(string(argv[1])+".best");for(int i:x)fout<<i<<" ";fout<<"\n";if(!H)return 0;}
  int g=holes[R()%H];int bestscore=INT_MAX,bi=-1,ba=-1,ties=0;
  // Exact targeted move neighborhood for one uncovered difference. Pair each existing x with target hole.
  for(int j=0;j<50;j++){
   int a=x[j]^g;if(used[a])continue;int qnew=a>>6,fi=-1;for(int k=0;k<n;k++)if(q[k]==qnew){fi=k;break;}if(fi<0)continue;
   // First count new pairs with all original points (one removal will subtract a^old).
   int added=0;for(int k=0;k<50;k++){int d=a^x[k];newmask[d]=1;added+=(d!=0&&cnt[d]==0);}
   for(int i=start[fi];i<start[fi]+sz[fi];i++)if(!fixed[i]){
    int old=x[i],loss=0,gain=added-(cnt[a^old]==0);for(int k=0;k<50;k++)if(k!=i){int d=old^x[k];if(cnt[d]==1 && (!newmask[d]||d==(a^old)))loss++;}
    int score=loss-gain;if(tabu[a]>it&&H+score>=best)score+=10;
    // tie by random candidate sampling; maintain aspiration
    if(score<bestscore){bestscore=score;bi=i;ba=a;ties=1;}else if(score==bestscore&&R()%++ties==0){bi=i;ba=a;}
   }
   for(int k=0;k<50;k++)newmask[a^x[k]]=0;
  }
  if(bi<0||it-last>20000){last=it;for(int k=0;k<4;k++){int i;do{i=R()%50;}while(fixed[i]);int a;do{a=(q[fiber[i]]<<6)|(R()%64);}while(used[a]);apply(i,a);}continue;}
  tabu[x[bi]]=it+8+(R()%9);apply(bi,ba);
 }
 cerr<<"DONE best "<<best<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
}
