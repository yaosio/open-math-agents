#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 int base[64]={};for(int i=0,a;i<50;i++){cin>>a;base[a>>4]++;}
 int sg[128][128];for(int q=0;q<128;q++)for(int a=0;a<128;a++)sg[q][a]=1-2*(__builtin_popcount(q&a)&1);
 int threshold=argc>1?atoi(argv[1]):8;string tag;set<string>parents;long long inp=0,tests=0,pass=0;int n[128],C[128],w[128];
 while(cin>>tag){if(tag!="PROFILE")return 1;int total=0;for(int &x:n){cin>>x;total+=x;}assert(total==50);inp++;
  for(int q=0;q<128;q++){int c=0;w[q]=0;for(int a=0;a<128;a++){c+=n[a]*n[a^q];w[q]+=n[a]*sg[q][a];}C[q]=(c-(q?0:50))/2;assert(C[q]>=(q?8:7));if(q)assert(abs(w[q])<=16);}
  vector<int>ord(128);iota(ord.begin(),ord.end(),0);sort(ord.begin(),ord.end(),[&](int a,int b){return C[a]-(a?8:7)<C[b]-(b?8:7);});
  for(int a=0;a<128;a++)if(n[a])for(int b=0;b<128;b++)if((a&63)!=(b&63)&&n[b]<8){tests++;bool ok=true;
   for(int q:ord){int delta=n[b^q]-n[a^q]+(q==0?1:q==(a^b)?-1:0);if(C[q]+delta<(q?8:7)){ok=false;break;}}if(!ok)continue;
   for(int q=1;q<128;q++)if(abs(w[q]+sg[q][b]-sg[q][a])>16){ok=false;break;}if(!ok)continue;
   n[a]--;n[b]++;int dist=0;string s;for(int x=0;x<64;x++){int v=n[x]+n[x+64];dist+=abs(v-base[x]);s+=char(v);}
   if(dist>=threshold){pass++;parents.insert(s);}n[a]++;n[b]--;
  }
 }
 for(auto&s:parents){cout<<"PROFILE";for(unsigned char x:s)cout<<" "<<(int)x;cout<<'\n';}
 cerr<<"inputs "<<inp<<" moves "<<tests<<" passing "<<pass<<" parents "<<parents.size()<<endl;
}
