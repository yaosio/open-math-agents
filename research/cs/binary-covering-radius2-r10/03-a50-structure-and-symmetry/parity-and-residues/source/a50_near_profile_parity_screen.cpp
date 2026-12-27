#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int main(){
 int n[64],cap[64],freq[65]={};string tag;long long total=0,rejZ=0,rejCollision=0,live=0;
 while(cin>>tag){if(tag!="PROFILE")return 1;for(int &x:n)cin>>x;total++;
 U rows[64]={};auto add=[&](U x){for(int i=63;i>=0;i--)if(x>>i&1){if(rows[i])x^=rows[i];else{rows[i]=x;break;}}};auto red=[&](U x){for(int i=63;i>=0;i--)if((x>>i&1)&&rows[i])x^=rows[i];return x;};
 for(int q=0;q<64;q++){
  int sum=0;for(int a=0;a<64;a++)sum+=n[a]*n[a^q];cap[q]=(sum-(q?0:50))/2;
  if(cap[q]!=(q?16:15))continue;
  U row=0;for(int a=0;a<64;a++)if(n[a]>0&&(q?n[a^q]&1:!(n[a]&1)))row|=1ULL<<a;add(row);
 }
 int rank=0;for(U x:rows)rank+=x!=0;freq[rank]++;
 U c[64];bool ok=true;for(int a=0;a<64;a++){c[a]=red(1ULL<<a);if(n[a]==2&&!c[a])ok=false;}
 if(!ok){rejZ++;continue;}
 // Exact singleton labels forced equal, or two doubles forced to share their internal direction.
 for(int q=1;q<64&&ok;q++){
  set<U> seen;int extra=0;
  for(int a=0;a<64;a++){int b=a^q;if(a>=b||!n[a]||!n[b])continue;
   if(n[a]==1&&n[b]==1){if(!seen.insert(c[a]^c[b]).second)extra++;}
   if(n[a]==2&&n[b]==2&&c[a]==c[b])extra+=2;
  }
  if(extra>cap[q]-16)ok=false;
 }
 if(!ok){rejCollision++;continue;}live++;cout<<"PROFILE";for(int x:n)cout<<" "<<x;cout<<'\n';
 }
 cerr<<"total "<<total<<" zero "<<rejZ<<" collision "<<rejCollision<<" live "<<live<<" rank hist";for(int i=0;i<65;i++)if(freq[i])cerr<<" "<<i<<":"<<freq[i];cerr<<endl;
}
