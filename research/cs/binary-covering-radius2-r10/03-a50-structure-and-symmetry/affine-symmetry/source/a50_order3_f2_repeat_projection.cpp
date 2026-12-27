#include<bits/stdc++.h>
using namespace std;int P[21],pid[64],tri[21][21][3],p[21],load[21],ord[21],root,wt,capL;vector<int>lines[21];long long nodes,full,pass;
int rot(int x){int y=0;for(int i=0;i<3;i++)y|=(int[]){0,2,3,1}[x>>(2*i)&3]<<(2*i);return y;}
bool check(){
 int w[21];for(int i=0;i<21;i++)w[i]=(2+3*root)*p[i]+p[i]*p[i];
 for(int i=0;i<21;i++)if(p[i])for(int j=i+1;j<21;j++)if(p[j])for(int t:tri[i][j])w[t]+=p[i]*p[j];
 return *min_element(w,w+21)>=16;
}
int main(int argc,char**argv){
 root=atoi(argv[1]);wt=(root==3)?1:2;capL=7-root;
 int n=0;for(int i=1;i<64;i++){int j=rot(i),k=rot(j);if(i==min({i,j,k})){pid[i]=pid[j]=pid[k]=n;P[n++]=i;}}
 set<int> ls;for(int i=0;i<21;i++)for(int j=i+1;j<21;j++){int mask=(1<<i)|(1<<j),x=P[j];for(int k=0;k<3;k++){int t=pid[P[i]^x];tri[i][j][k]=tri[j][i][k]=t;mask|=1<<t;x=rot(x);}ls.insert(mask);}
 vector<int>L(ls.begin(),ls.end());for(int i=0;i<21;i++)for(int j=0;j<21;j++)if(L[j]>>i&1)lines[i].push_back(j);
 iota(ord,ord+21,0);int a=pid[1],b=pid[4];swap(ord[0],ord[a]);int at=find(ord,ord+21,b)-ord;swap(ord[1],ord[at]);
 // root3: all distinct; root2: at least one occupied point of weight2.
 // Normalize two occupied points; for root2 choose one weight2 and the second max.
 for(int wb=wt;wb>=1;wb--){int wa=wt;fill(p,p+21,0);fill(load,load+21,0);p[a]=wa;p[b]=wb;for(int i:{a,b})for(int l:lines[i])load[l]+=p[i];
  nodes=full=pass=0;
  function<void(int,int)>rec=[&](int pos,int rem){nodes++;if(rem<0||rem>(21-pos)*wb)return;if(pos==21){if(rem)return;full++;if(check()){pass++;cout<<"PROFILE";for(int x:p)cout<<" "<<x;cout<<'\n';}return;}int i=ord[pos],mx=min(rem,wb);for(int l:lines[i])mx=min(mx,capL-load[l]);for(int w=0;w<=mx;w++){p[i]=w;for(int l:lines[i])load[l]+=w;rec(pos+1,rem-w);for(int l:lines[i])load[l]-=w;}p[i]=0;};
  rec(2,16-root-wa-wb);cerr<<"root "<<root<<" fixed "<<wa<<wb<<" nodes "<<nodes<<" full "<<full<<" pass "<<pass<<endl;
 }
}
