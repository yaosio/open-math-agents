#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using Mask=array<U,16>;
int A[50],C[1024],qid[1024],g[7],part[7],np;vector<int>cosets[16];Mask S[1024];long long roots,leaves,prunes,sol,raw,byshape;int best=1000;vector<int>sizes;
int pc(Mask m){int z=0;for(U x:m)z+=__builtin_popcountll(x);return z;}
void leaf(int score){leaves++;if(score<75)return;Mask t{};for(int j=0;j<7;j++)for(int k=0;k<16;k++)t[k]^=S[g[j]][k];int w=pc(t);if(w<best){best=w;cerr<<"best weight "<<w<<" g";for(int x:g)cerr<<" "<<x;cerr<<" score "<<score<<" leaves "<<leaves<<endl;}if(w!=50)return;vector<int>P;for(int i=0;i<1024;i++)if(t[i>>6]>>(i&63)&1)P.push_back(i);bitset<1024>cov;for(int i=0;i<50;i++)for(int j=0;j<i;j++)cov[P[i]^P[j]]=1;cerr<<"WEIGHT50 holes "<<1023-cov.count()<<endl;if(cov.count()==1023){sol++;for(int x:P)cout<<x<<" ";cout<<endl;}}
int ub(int pos){ // upper bound all not-yet-assigned pairs, according to fixed group plan
 int r=0;for(int i=pos;i<7;i++)for(int j=0;j<i;j++)r+=(part[i]==part[j]?5:3);return r;
}
void dfs(int pos,int score,int lastcos=-1,int lo=0){
 if(score+ub(pos)<75){prunes++;return;}
 if(pos==7){leaf(score);return;}
 int grp=part[pos],prev=part[pos-1];
 if(grp==0){auto&V=cosets[0];for(int i=lo;i<(int)V.size();i++){int x=V[i],s=score;for(int j=0;j<pos;j++)s+=C[x^g[j]];g[pos]=x;dfs(pos+1,s,0,i+1);}return;}
 // pick new coset in increasing coset ID (unless group sizes differ, enumerate ordered distinct cosets)
 if(grp!=prev){if(pos==sizes[0])roots++;for(int q=1;q<16;q++){bool used=false;for(int j=0;j<pos;j++)if(qid[g[j]]==q)used=true;if(used)continue;
 // for equal-sized consecutive groups pick ordered q
 if(grp>1&&sizes[grp]==sizes[grp-1]&&q<=lastcos)continue;
 int k=sizes[grp];vector<int>scores;for(int x:cosets[q]){int s=0;for(int j=0;j<pos;j++)s+=C[x^g[j]];scores.push_back(s);}sort(scores.rbegin(),scores.rend());int mx=accumulate(scores.begin(),scores.begin()+k,0);int base=0;for(int j=pos;j<pos+k;j++)for(int i=0;i<pos;i++)base+=(part[j]==part[i]?5:3);
 if(score+ub(pos)-base+mx<75){prunes++;continue;}
 for(int i=0;i<64;i++){int x=cosets[q][i],s=score;for(int j=0;j<pos;j++)s+=C[x^g[j]];g[pos]=x;dfs(pos+1,s,q,i+1);}}
 }else{int q=lastcos;for(int i=lo;i<64;i++){int x=cosets[q][i],s=score;for(int j=0;j<pos;j++)s+=C[x^g[j]];g[pos]=x;dfs(pos+1,s,q,i+1);}}
}
int main(int argc,char**argv){for(int&i:A)cin>>i;for(int i=0;i<50;i++)for(int j=0;j<i;j++)C[A[i]^A[j]]++;vector<int>Uspan{0};bitset<1024>in;in[0]=1;for(int x=1;x<1024;x++)if(C[x]>=4&&!in[x]){int n=Uspan.size();for(int i=0;i<n;i++){int z=Uspan[i]^x;Uspan.push_back(z);in[z]=1;}}assert(Uspan.size()==64);
 fill(qid,qid+1024,-1);int q=0;for(int x=0;x<1024;x++)if(qid[x]<0){for(int u:Uspan){int z=u^x;qid[z]=q;cosets[q].push_back(z);}sort(cosets[q].begin(),cosets[q].end());q++;}assert(q==16);
 for(int x=0;x<1024;x++)for(int a:A){int z=a^x;S[x][z>>6]|=1ULL<<(z&63);}
 vector<vector<int>>shapes={{7},{6,1},{5,2},{5,1,1},{4,3},{4,2,1},{4,1,1,1},{3,3,1}};int start=argc>1?atoi(argv[1]):0,stop=argc>2?atoi(argv[2]):8;
 for(int k=start;k<stop;k++){sizes=shapes[k];np=sizes.size();int i=0;for(int j=0;j<np;j++)for(int z=0;z<sizes[j];z++)part[i++]=j;g[0]=0;long long l=leaves,p=prunes,r=roots;dfs(1,0,0,1);cerr<<"SHAPE "<<k<<" leaves "<<leaves-l<<" prunes "<<prunes-p<<" roots "<<roots-r<<" best "<<best<<" solutions "<<sol<<endl;}
}
