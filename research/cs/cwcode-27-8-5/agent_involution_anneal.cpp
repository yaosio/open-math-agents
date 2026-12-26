// t=6 invariant branches, all 13 quotient groups replication 5.
#include <bits/stdc++.h>
using namespace std;
mt19937_64 rng(1234847);
int g[13][5],s[13][5],cnt[13][13][2],score;
inline bool forbidden(int a,int b){return a<12 && b<12 && a/2==b/2;}
inline void edge(int a,int b,int bit,int d){if(a>b) swap(a,b);auto &c=cnt[a][b][bit]; if(forbidden(a,b)) score+=d*3; else {if(d>0)score+=c;else score-=c-1;} c+=d;}
inline void row(int a,int d){for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)edge(g[a][i],g[a][j],s[a][i]^s[a][j],d);}
bool contains(int r,int v){for(int j=0;j<5;j++)if(g[r][j]==v)return true;return false;}
int main(int argc,char**argv){if(argc>1) rng.seed(stoull(argv[1])); int best=999; long long ittot=0;
for(int restart=0;restart<1000;restart++){
vector<int> p(13);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);
for(int a=0;a<13;a++)for(int b=0;b<5;b++){g[a][b]=p[(a+b)%13];s[a][b]=rng()&1;}
if(argc>2){for(int a=0;a<13;a++)if(contains(a,0)&&!contains(a,12)){for(int b=0;b<5;b++)if(g[a][b]==0)g[a][b]=12;break;}}
memset(cnt,0,sizeof cnt);score=0;for(int a=0;a<13;a++)row(a,1);
int steps=1500000;for(int i=0;i<steps;i++,ittot++){
 double t=1.6*pow(0.10,(double)i/steps);int a=rng()%13,b=rng()%13,x=rng()%5,y=rng()%5;bool flip=rng()%4==0;
 if(!flip&&(a==b||contains(a,g[b][y])||contains(b,g[a][x])))continue;
 int old=score;row(a,-1);if(!flip)row(b,-1);
 if(flip)s[a][x]^=1;else{swap(g[a][x],g[b][y]);if(rng()&1){s[a][x]^=1;s[b][y]^=1;}}
 // undo must know whether toggled
 row(a,1);if(!flip)row(b,1);
 if(score>old && generate_canonical<double,53>(rng)>exp((old-score)/t)){
  row(a,-1);if(!flip)row(b,-1);
  if(flip)s[a][x]^=1;else swap(g[a][x],g[b][y]);
  row(a,1);if(!flip)row(b,1);
  // signed toggles weren't stored. If toggled changed score, undo toggles now.
  if(score!=old&&!flip){row(a,-1);row(b,-1);s[a][x]^=1;s[b][y]^=1;row(a,1);row(b,1);}
  // if equal score but signs changed, accepted neutral sign move, fine.
 }
 if(score<best){best=score;cerr<<"best "<<best<<" steps "<<ittot<<" restart "<<restart<<endl;for(int a=0;a<13;a++){for(int b=0;b<5;b++)cerr<<2*g[a][b]+s[a][b]<<' ';cerr<<endl;}}
 if(score==0){for(int a=0;a<13;a++){for(int b=0;b<5;b++)cout<<2*g[a][b]+s[a][b]<<' ';cout<<endl;}return 0;}
}
}
}
