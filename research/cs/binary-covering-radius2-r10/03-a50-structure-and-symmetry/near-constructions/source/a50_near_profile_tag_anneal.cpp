#include<bits/stdc++.h>
using namespace std;int n[64],base[50],A[50],cnt[1024],bestA[50];bool used[1024];mt19937 rng(88213);int holes,best=1024;
int delta(int i,int p,bool apply){int d=0,x=A[i];if(used[p])return 9999;for(int j=0;j<50;j++)if(i!=j){int q=x^A[j],r=p^A[j];if(!--cnt[q])d++;if(!cnt[r]++)d--;}if(apply){used[x]=0;used[p]=1;A[i]=p;holes+=d;}else for(int j=0;j<50;j++)if(i!=j){cnt[x^A[j]]++;cnt[p^A[j]]--;}return d;}
void init(bool seeded){
 fill(used,used+1024,0);int k=0,need[64];copy(n,n+64,need);
 if(seeded){
  vector<int> B(base,base+50);shuffle(B.begin(),B.end(),rng);
  for(int a:B)if(need[a>>4]){need[a>>4]--;used[a]=1;A[k++]=a;}
 }
 for(int q=0;q<64;q++)while(need[q]--){int p;do{p=(q<<4)|(rng()%16);}while(used[p]);used[p]=1;A[k++]=p;}assert(k==50);
 fill(cnt,cnt+1024,0);for(int i=0;i<50;i++)for(int j=0;j<i;j++)cnt[A[i]^A[j]]++;holes=0;for(int d=1;d<1024;d++)holes+=!cnt[d];
}
int main(int argc,char**argv){for(int &x:base)cin>>x;int steps=atoi(argv[1]),runs=atoi(argv[2]);string tag;int id=0;
 while(cin>>tag){if(tag!="PROFILE")break;for(int &x:n)cin>>x;int local=1024;
  for(int run=0;run<runs;run++){
   init(run!=runs-1||runs==1);int initial=holes;
   for(int it=0;it<steps;it++){
    int i=rng()%50,p=(A[i]&~15)|(rng()%16),d=delta(i,p,false);
    if(rng()%4&&holes){
     // Select a hole and a matching fibre pair, then propose tag repair.
     for(int t=0;t<4;t++){int h=1+rng()%1023;if(cnt[h])continue;int j=rng()%50,q=A[j]^h;for(int r=0;r<50;r++)if((A[r]>>4)==(q>>4)&&r!=j&&!used[q]){int e=delta(r,q,false);if(e<d)i=r,p=q,d=e;}}
    }
    double frac=(it%(max(1,steps/3)))/double(max(1,steps/3)),temp=2*pow(0.08/2.,frac);
    if(d<=0||generate_canonical<double,32>(rng)<exp(-d/temp))delta(i,p,true);
    if(holes<local)local=holes;
    if(holes<best){best=holes;copy(A,A+50,bestA);cout<<"BEST "<<best<<" profile "<<id<<" run "<<run<<" iter "<<it<<" points";for(int a:A)cout<<" "<<a;cout<<endl;if(!best)return 0;}
   }
  }
  cout<<"profile "<<id++<<" local "<<local<<" global "<<best<<endl;
 }
}
