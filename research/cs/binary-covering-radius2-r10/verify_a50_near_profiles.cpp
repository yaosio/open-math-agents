#include<bits/stdc++.h>
using namespace std;
struct Add{array<int,3> x;array<int,3> pair;array<int,3> w;};
int base[64],n[64],C[64],W[64],sg[64][64],k;vector<int>bad,rm,order;vector<Add>as;set<string> result;long long removals=0,tests=0;
void check(){
 removals++;
 for(int q=0;q<64;q++){int c=0;W[q]=0;for(int i=0;i<64;i++){c+=n[i]*n[i^q];W[q]+=n[i]*sg[q][i];}C[q]=(c-(q?0:50-k))/2;}
 order.clear();for(int q=0;q<64;q++)order.push_back(q);sort(order.begin(),order.end(),[](int a,int b){return C[a]-(a?16:15)<C[b]-(b?16:15);});
 for(auto &s:as){
  bool ok=true;for(int j=0;j<(int)bad.size();j++)if(abs(W[bad[j]]+s.w[j])>16){ok=false;break;}if(!ok)continue;
  for(int i=0;i<k;i++)if(n[s.x[i]]<base[s.x[i]]){ok=false;break;}if(!ok)continue;tests++;
  for(int q:order){
   int z=C[q];for(int i=0;i<k;i++)z+=n[s.x[i]^q];for(int i=0;i<k*(k-1)/2;i++)z+=s.pair[i]==q;
   if(z<(q?16:15)){ok=false;break;}
  }if(!ok)continue;
  for(int q=1;q<64;q++){int v=W[q];for(int i=0;i<k;i++)v+=sg[q][s.x[i]];if(abs(v)>16){ok=false;break;}}if(!ok)continue;
  string key;for(int a=0;a<64;a++){int z=n[a];for(int i=0;i<k;i++)z+=a==s.x[i];key+=char(z);}result.insert(key);
 }
}
void remove_rec(int start,int left){if(!left){check();return;}for(int a=start;a<64;a++)if(n[a]){n[a]--;remove_rec(a,left-1);n[a]++;}}
int main(int argc,char**argv){
 k=atoi(argv[1]);for(int i=0,a;i<50;i++){cin>>a;base[a>>4]++;}
 for(int q=0;q<64;q++){int w=0;for(int a=0;a<64;a++){sg[q][a]=1-2*(__builtin_popcount(a&q)&1);w+=base[a]*sg[q][a];}if(q&&abs(w)>16)bad.push_back(q);}
 assert(bad.size()==3);
 vector<int>s;function<void(int,int)> gen=[&](int start,int left){if(left){for(int a=start;a<64;a++){s.push_back(a);gen(a,left-1);s.pop_back();}return;}Add z={};for(int i=0;i<k;i++)z.x[i]=s[i];for(int i=0,t=0;i<k;i++)for(int j=0;j<i;j++)z.pair[t++]=s[i]^s[j];for(int j=0;j<3;j++)for(int a:s)z.w[j]+=sg[bad[j]][a];as.push_back(z);};
 gen(0,k);copy(base,base+64,n);remove_rec(0,k);
 string tag;set<string> target;while(cin>>tag){assert(tag=="PROFILE");string z;for(int i=0,a;i<64;i++){cin>>a;z+=char(a);}target.insert(z);}
 assert(result==target);cout<<"PASS radius "<<k<<" exact removal sets "<<removals<<" add multisets "<<as.size()<<" tested "<<tests<<" profiles "<<result.size()<<endl;
}
