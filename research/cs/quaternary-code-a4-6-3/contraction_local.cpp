#include<bits/stdc++.h>
using namespace std;
int main(int ac,char**av){ifstream f(av[1]);string s;vector<string>C;while(f>>s)C.push_back(s);int N=C.size(),n=C[0].size(),d=atoi(av[2]),target=atoi(av[3]),steps=atoi(av[4]),seed=atoi(av[5]);mt19937 r(seed);int pi[5][5],z=0;vector<pair<int,int>>pairv;for(int a=0;a<5;a++)for(int b=a+1;b<5;b++){pi[a][b]=pi[b][a]=z++;pairv.push_back({a,b});}
vector<vector<array<int8_t,12>>>P(N,vector<array<int8_t,12>>(N));for(int i=0;i<N;i++)for(int j=0;j<i;j++){for(int k=0;k<n;k++){int a=C[i][k]-'0',b=C[j][k]-'0';P[i][j][k]=P[j][i][k]=a==b?-1:pi[a][b];}}
vector<int>map(n);vector<vector<uint8_t>>D(N,vector<uint8_t>(N));vector<int>active,cnt(N),tabu(N);vector<bool>in(N);int E=0,best=INT_MAX;
auto rebuild=[&](){for(int i=0;i<N;i++)for(int j=0;j<i;j++){int h=0;for(int k=0;k<n;k++)h+=P[i][j][k]>=0&&P[i][j][k]!=map[k];D[i][j]=D[j][i]=h;}fill(cnt.begin(),cnt.end(),0);E=0;for(int x:active)for(int y=0;y<N;y++)if(x!=y&&D[x][y]<d){cnt[y]++;if(in[y]&&x<y)E++;}};
auto add=[&](int a){E+=cnt[a];in[a]=true;active.push_back(a);for(int j=0;j<N;j++)if(j!=a&&D[a][j]<d)cnt[j]++;};
auto del=[&](int a){E-=cnt[a];in[a]=false;auto p=find(active.begin(),active.end(),a);*p=active.back();active.pop_back();for(int j=0;j<N;j++)if(j!=a&&D[a][j]<d)cnt[j]--;};
auto save=[&](){ofstream o("answer-"+to_string(n)+"-"+to_string(d)+"-contraction-local.txt");vector<string>A;for(int j:active){string w;for(int k=0;k<n;k++){auto[a,b]=pairv[map[k]];int x=C[j][k]-'0';if(x==b)x=a;if(x>b)x--;w+=char('0'+x);}A.push_back(w);}for(int i=0;i<(int)A.size();i++)for(int j=0;j<i;j++){int h=0;for(int k=0;k<n;k++)h+=A[i][k]!=A[j][k];assert(h>=d);}for(auto&w:A)o<<w<<"\n";};
auto t=chrono::steady_clock::now();for(int it=0;it<steps;it++){
 if(it%2000==0){for(int&m:map)m=r()%10;active.clear();fill(in.begin(),in.end(),false);fill(tabu.begin(),tabu.end(),0);rebuild();while((int)active.size()<target){int w=-1;for(int z=0;z<N;z++)if(!in[z]&&(w<0||cnt[z]<cnt[w]||cnt[z]==cnt[w]&&r()%7==0))w=z;add(w);}}
 if(E<best){best=E;cout<<"best conflicts "<<best<<" step "<<it<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;if(!E){save();return 0;}}
 // Every possible word swap, and every one-coordinate merger change,
 // exactly score actual distance violations on current target set.
 int bs=100000,bx=-1,by=-1,bk=-1,bp=-1,ties=0;
 for(int y=0;y<N;y++)if(!in[y]&&tabu[y]<=it)for(int x:active){int val=cnt[y]-cnt[x]-(D[x][y]<d);if(val<bs){bs=val;bx=x;by=y;ties=1;}else if(val==bs&&r()%++ties==0){bx=x;by=y;}}
 for(int k=0;k<n;k++){int delta[10]{};for(int i=0;i<(int)active.size();i++)for(int j=0;j<i;j++){int a=active[i],b=active[j],q=P[a][b][k];if(q<0)continue;int h=D[a][b];if(q==map[k]&&h==d-1)for(int p=0;p<10;p++)if(p!=q)delta[p]--;else{}else if(q!=map[k]&&h==d)delta[q]++;}
  for(int p=0;p<10;p++)if(p!=map[k]&&delta[p]<bs){bs=delta[p];bk=k;bp=p;}}
 if(bk>=0){map[bk]=bp;rebuild();}
 else{if(bx<0){bx=active[r()%active.size()];do by=r()%N;while(in[by]);}del(bx);add(by);tabu[bx]=it+4+r()%12;}
 if(it%100==99&&E>0&&r()%2==0){int k=r()%n;map[k]=r()%10;rebuild();}
 }
 cout<<"DONE best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
