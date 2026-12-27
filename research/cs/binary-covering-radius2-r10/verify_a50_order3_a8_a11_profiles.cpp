#include<bits/stdc++.h>
using namespace std;int fcount,mass,linecap;int x[21],P[21],id[64],L[21][5],cnt=0;set<string> actual;
int rot(int a){int b=0;for(int j=0;j<3;j++)b|=(int[]){0,2,3,1}[a>>(2*j)&3]<<(2*j);return b;}
void verify(){
 for(int i=0;i<21;i++){int w=0;for(int j:L[i])w+=x[j];if(w>linecap)return;}
 int c[21];for(int i=0;i<21;i++)c[i]=fcount*x[i]+x[i]*(x[i]-1)/2+(x[i]!=0);
 for(int i=0;i<21;i++)if(x[i])for(int j=0;j<i;j++)if(x[j]){
  int y=P[j];for(int k=0;k<3;k++){c[id[P[i]^y]]+=x[i]*x[j];y=rot(y);}
 }
 if(*min_element(c,c+21)<16)return;
 string s;for(int z:x)s+=char('0'+z);actual.insert(s);
}
void assign(int val,int left,int mask,const function<void()>&done){
 if(!left){done();return;}while(__builtin_popcount((unsigned)mask)>=left){
  int i=__builtin_ctz((unsigned)mask);mask&=mask-1;x[i]=val;assign(val,left-1,mask,done);x[i]=0;}
}
int main(int argc,char**argv){fcount=atoi(argv[1]);mass=(50-fcount)/3;linecap=mass-9;int maxm=(5*linecap-mass)/4;
 for(int a=1;a<64;a++){int b=rot(a),c=rot(b);if(a==min({a,b,c})){id[a]=id[b]=id[c]=cnt;P[cnt++]=a;}}assert(cnt==21);
 // Independent construction of projective lines as kernels of F4-linear forms.
 auto mul=[&](int a,int b){int s=0;if(b&1)s^=a;if(b&2)s^=(int[]){0,2,3,1}[a];return s;};
 for(int i=0;i<21;i++){int n=0;for(int j=0;j<21;j++){int z=0;for(int t=0;t<3;t++)z^=mul((P[i]>>(2*t))&3,(P[j]>>(2*t))&3);if(z==0)L[i][n++]=j;}assert(n==5);}
 int a=id[1],b=id[4],all=((1<<21)-1)^((1<<a)|(1<<b));
 for(auto [u,v]:vector<pair<int,int>>{{2,2},{2,1},{1,1}}){
  if(u>maxm)continue;x[a]=u;x[b]=v;
  for(int c3=0;c3<=5;c3++)for(int c2=0;c2<=7;c2++){
   int c1=mass-u-v-3*c3-2*c2;
   if(c1<0||c3+c2+c1>19||c3||(v==1&&c2))continue;
   
   assign(3,c3,all,[&](){
    int p=all;for(int i=0;i<21;i++)if(x[i])p&=~(1<<i);
    assign(2,c2,p,[&](){
     int q=p;for(int i=0;i<21;i++)if(x[i])q&=~(1<<i);
     assign(1,c1,q,verify);
    });
   });
  }
 }
 set<string> ref;string s;while(cin>>s)ref.insert(s);
 assert(ref==actual);cout<<"PASS independent profile enumeration "<<actual.size()<<" exact labeled profiles"<<endl;
}
