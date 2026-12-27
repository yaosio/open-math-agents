#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){int threshold=argc>1?atoi(argv[1]):8;
 int orig[64]={};for(int i=0,a;i<50;i++){cin>>a;orig[a>>4]++;}
 string tag;set<string>seen;int n[64],C[64],w[64];long long all=0,pass=0,inputs=0;
 while(cin>>tag){if(tag!="PROFILE")return 1;for(int &x:n)cin>>x;inputs++;
  for(int q=0;q<64;q++){int c=0;w[q]=0;for(int a=0;a<64;a++){c+=n[a]*n[a^q];w[q]+=n[a]*(1-2*(__builtin_popcount(q&a)&1));}C[q]=(c-(q?0:50))/2;}
  vector<int> order(64);iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[&](int a,int b){return C[a]-(a?16:15)<C[b]-(b?16:15);});
  for(int a=0;a<64;a++)if(n[a])for(int b=0;b<64;b++)if(a!=b&&n[b]<16){all++;bool ok=true;
   for(int q:order){int delta=n[b^q]-n[a^q]+(q==0?1:q==(a^b)?-1:0);if(C[q]+delta<(q?16:15)){ok=false;break;}}if(!ok)continue;
   for(int q=1;q<64;q++){int d=((__builtin_popcount(q&b)&1)?-1:1)-((__builtin_popcount(q&a)&1)?-1:1);if(abs(w[q]+d)>16){ok=false;break;}}if(!ok)continue;
   n[a]--;n[b]++;int dist=0;for(int p=0;p<64;p++)dist+=abs(n[p]-orig[p]);
   if(dist>=threshold){string s;for(int x:n)s+=char(x);seen.insert(s);pass++;}
   n[a]++;n[b]--;
  }
 }
 for(auto &s:seen){cout<<"PROFILE";for(unsigned char x:s)cout<<" "<<(int)x;cout<<'\n';}
 cerr<<"inputs "<<inputs<<" proposals "<<all<<" passing moves "<<pass<<" distinct "<<seen.size()<<endl;
}
