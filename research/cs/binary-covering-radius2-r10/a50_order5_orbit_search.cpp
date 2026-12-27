#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using Mask=array<U,4>;
Mask OR(Mask a,const Mask&b){for(int i=0;i<4;i++)a[i]|=b[i];return a;}
int cnt(Mask a){int c=0;for(U x:a)c+=__builtin_popcountll(x);return c;}
void mark(Mask&a,int b){if(b>=0)a[b/64]|=1ULL<<(b%64);}
int mul(int a,int b){int x=0;while(b){if(b&1)x^=a;b>>=1;a<<=1;if(a&16)a^=19;}return x;}
int tr(int x){return (x&768)|mul(x&15,8)|(mul(x>>4&15,8)<<4);}
int ids[1024],norb=0;
vector<vector<int>>orb;
vector<int>block;Mask self[204],pairc[204][204];
void init(){
 fill(ids,ids+1024,-1);
 for(int x=1;x<1024;x++)if(ids[x]<0){vector<int>L;int y=x;do{L.push_back(y);ids[y]=norb;y=tr(y);}while(y!=x);orb.push_back(L);norb++;if(L.size()==5)block.push_back(norb-1);}
 assert(norb==207&&block.size()==204);for(int i=0;i<204;i++){auto A=orb[block[i]];for(int x:A)for(int y:A)mark(self[i],ids[x^y]);for(int j=0;j<i;j++){for(int x:A)for(int y:orb[block[j]])mark(pairc[i][j],ids[x^y]);pairc[j][i]=pairc[i][j];}}
}
int label(int b){return orb[block[b]][0]>>8;}
int main(int argc,char**argv){init();int trials=atoi(argv[1]),steps=atoi(argv[2]);mt19937 rng(atoi(argv[3]));int H[3][4]={{1,3,3,3},{2,2,2,4},{2,2,3,3}};int global=0;vector<int>all[4];for(int b=0;b<204;b++)all[label(b)].push_back(b);
 for(int trl=0;trl<trials;trl++){
 int h=trl%3,V[10],N=0;bool used[204]={};for(int z=0;z<4;z++){shuffle(all[z].begin(),all[z].end(),rng);for(int k=0;k<H[h][z];k++){V[N++]=all[z][k];used[V[N-1]]=true;}}
 int best=0,bestV[10],tabu[204]={},last=0;for(int t=1;t<=steps;t++){
 Mask total{};for(int i=0;i<10;i++){total=OR(total,self[V[i]]);for(int j=0;j<i;j++)total=OR(total,pairc[V[i]][V[j]]);}int score=cnt(total);
 if(score>best){best=score;copy(V,V+10,bestV);last=t;}if(score>global){global=score;cerr<<"best "<<global<<" missing "<<207-global<<" trial "<<trl<<" step "<<t<<" histogram "<<h<<" blocks ";for(int b:V)cerr<<b<<",";cerr<<endl;}
 if(score==207){cout<<"WITNESS ";for(int b:V)for(int x:orb[block[b]])cout<<x<<" ";cout<<endl;return 0;}
 if(t-last>100){for(int b:V)used[b]=false;copy(bestV,bestV+10,V);for(int b:V)used[b]=true;for(int k=0;k<3;k++){int i=rng()%10,z=label(V[i]);int b;do b=all[z][rng()%51];while(used[b]);used[V[i]]=false;used[b]=true;V[i]=b;}fill(tabu,tabu+204,0);last=t;continue;}
 int bi=-1,bp=-1,bs=-1,n=0;
 for(int i=0;i<10;i++){
 Mask fixed{};for(int j=0;j<10;j++)if(i!=j){fixed=OR(fixed,self[V[j]]);for(int k=0;k<j;k++)if(k!=i)fixed=OR(fixed,pairc[V[j]][V[k]]);}
 for(int b:all[label(V[i])])if(!used[b]){
 Mask m=OR(fixed,self[b]);for(int j=0;j<10;j++)if(j!=i)m=OR(m,pairc[b][V[j]]);int s=cnt(m);
 if(tabu[b]>t&&s<=best)continue;if(s>bs){bi=i;bp=b;bs=s;n=1;}else if(s==bs&&rng()%++n==0){bi=i;bp=b;}
 }}
 if(bi<0)break;tabu[V[bi]]=t+4+rng()%8;used[V[bi]]=false;V[bi]=bp;used[bp]=true;
 }
 cout<<"RESULT "<<trl<<" histogram "<<h<<" covered "<<best<<" ";for(int b:bestV)cout<<b<<",";cout<<endl;
 }
}
