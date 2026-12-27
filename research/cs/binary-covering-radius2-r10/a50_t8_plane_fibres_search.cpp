#include<bits/stdc++.h>
using namespace std;
vector<array<int,4>>conf;vector<int>choice[8];int G[8],E[2],R[256],cur;mt19937 rng(20261227);
int pen(int d,int n){return max(0,2-(d==0)-n);}
int upd(int d,int s){int a=R[d];R[d]+=s;return pen(d,R[d])-pen(d,a);}
int movegroup(int y,int g,bool commit){
 int old=G[y];if(g==old)return 0;int delta=0;for(int a:conf[old])for(int z=0;z<8;z++)if(z!=y)for(int b:conf[G[z]])delta+=upd(((y^z)<<5)|(a^b),-1);
 for(int a:conf[old])for(int b:E)delta+=upd(((y<<5)|a)^b,-1);
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)delta+=upd(conf[old][i]^conf[old][j],-1);
 for(int a:conf[g])for(int z=0;z<8;z++)if(z!=y)for(int b:conf[G[z]])delta+=upd(((y^z)<<5)|(a^b),1);
 for(int a:conf[g])for(int b:E)delta+=upd(((y<<5)|a)^b,1);
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)delta+=upd(conf[g][i]^conf[g][j],1);
 if(commit){G[y]=g;cur+=delta;}
 else{for(int a:conf[old])for(int z=0;z<8;z++)if(z!=y)for(int b:conf[G[z]])upd(((y^z)<<5)|(a^b),1);
 for(int a:conf[old])for(int b:E)upd(((y<<5)|a)^b,1);for(int i=0;i<4;i++)for(int j=0;j<i;j++)upd(conf[old][i]^conf[old][j],1);
 for(int a:conf[g])for(int z=0;z<8;z++)if(z!=y)for(int b:conf[G[z]])upd(((y^z)<<5)|(a^b),-1);
 for(int a:conf[g])for(int b:E)upd(((y<<5)|a)^b,-1);for(int i=0;i<4;i++)for(int j=0;j<i;j++)upd(conf[g][i]^conf[g][j],-1);}
 return delta;
}
int moveextra(int i,int p,bool commit){int a=E[i];if(a==p)return 0;int d=0;for(int y=0;y<8;y++)for(int x:conf[G[y]]){int b=(y<<5)|x;d+=upd(a^b,-1);d+=upd(p^b,1);}d+=upd(a^E[1-i],-1)+upd(p^E[1-i],1);if(commit){E[i]=p;cur+=d;}else{for(int y=0;y<8;y++)for(int x:conf[G[y]]){int b=(y<<5)|x;upd(a^b,1);upd(p^b,-1);}upd(a^E[1-i],1);upd(p^E[1-i],-1);}return d;}
vector<int>base={0,1,2,4,8,16,3,28};
void setup(){fill(R,R+256,0);for(int i=0;i<8;i++){R[0]++;for(int j=0;j<i;j++)R[base[i]^base[j]]+=4;}vector<int>B;for(int y=0;y<8;y++)for(int p:conf[G[y]])B.push_back(y*32+p);B.push_back(E[0]);B.push_back(E[1]);for(int i=0;i<34;i++)for(int j=0;j<i;j++)R[B[i]^B[j]]++;cur=0;for(int d=0;d<256;d++)cur+=pen(d,R[d]);}
void out(const char*tag,int id,int s){cout<<tag<<" "<<id<<" score "<<s<<" ";for(int p:base)cout<<p<<","<<p<<",";for(int y=0;y<8;y++)for(int p:conf[G[y]])cout<<(256+y*32+p)<<",";for(int p:E)cout<<256+p<<",";cout<<endl;}
int main(int argc,char**argv){int trials=atoi(argv[1]),steps=atoi(argv[2]);int dirs[6][3]={{13,22,27},{13,23,26},{14,21,27},{14,23,25},{15,21,26},{15,22,25}};
 for(int i=0;i<6;i++){for(int z=0;z<32;z++){array<int,4>P={z,z^dirs[i][0],z^dirs[i][1],z^dirs[i][2]};sort(P.begin(),P.end());if(P[0]!=z)continue;int id=conf.size();conf.push_back(P);for(int y=0;y<8;y++)if((y&(y-1))!=0||z==0)choice[y].push_back(id);}}
 int global=999;for(int r=0;r<trials;r++){for(int y=0;y<8;y++)G[y]=choice[y][rng()%choice[y].size()];for(int&i:E)i=rng()%256;setup();int best=cur,B[8],F[2],last=0;copy(G,G+8,B);copy(E,E+2,F);
 for(int t=0;t<steps;t++){if(cur<best){best=cur;copy(G,G+8,B);copy(E,E+2,F);last=t;}if(cur<global){global=cur;out("BEST",r,cur);cerr<<"best "<<cur<<" trial "<<r<<" step "<<t<<endl;}if(cur==0){out("COVER",r,cur);break;}
 if(t-last>150){copy(B,B+8,G);copy(F,F+2,E);setup();for(int i=0;i<2;i++){int y=rng()%8;movegroup(y,choice[y][rng()%choice[y].size()],true);}last=t;}
 int y=rng()%10,bp=-1,bv=999,eq=0;
 if(y<8){for(int p:choice[y]){int s=movegroup(y,p,false);if(s<bv){bv=s;bp=p;eq=1;}else if(s==bv&&rng()%++eq==0)bp=p;}}
 else{for(int p=0;p<256;p++){int s=moveextra(y-8,p,false);if(s<bv){bv=s;bp=p;eq=1;}else if(s==bv&&rng()%++eq==0)bp=p;}}
 if(y<8)movegroup(y,bp,true);else moveextra(y-8,bp,true);
 if(t%50==0&&cur==best){int z=rng()%8;movegroup(z,choice[z][rng()%choice[z].size()],true);}
 }
 copy(B,B+8,G);copy(F,F+2,E);setup();out("RESULT",r,best);
 }}
