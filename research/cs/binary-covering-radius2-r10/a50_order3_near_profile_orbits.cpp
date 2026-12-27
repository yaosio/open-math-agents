#include<bits/stdc++.h>
using namespace std;
int main(){
 int n[64]={};for(int i=0,a;i<50;i++){cin>>a;n[a>>4]++;}
 vector<int>T;for(int i=0;i<64;i++)if(n[i]==3)T.push_back(i);assert(T.size()==6);
 // Core is disjoint union of two projective 2-spaces minus zero.
 vector<int> A={T[0]},B;for(int x:T)if(x!=T[0]&&find(T.begin(),T.end(),x^T[0])!=T.end())A.push_back(x);
 for(int x:T)if(find(A.begin(),A.end(),x)==A.end())B.push_back(x);
 assert(A.size()==3&&B.size()==3);
 int basis[6]={A[0],A[1],B[0],B[1]};vector<int> span={0};
 for(int i=0;i<4;i++){int z=span.size();for(int j=0;j<z;j++)span.push_back(span[j]^basis[i]);}
 for(int z=0,k=4;k<6;z++)if(find(span.begin(),span.end(),z)==span.end()){basis[k++]=z;int m=span.size();for(int j=0;j<m;j++)span.push_back(span[j]^z);}
 int U[6][6];vector<array<int,64>> aut;
 for(int swap=0;swap<2;swap++)for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)for(int c=0;c<3;c++)for(int d=0;d<3;d++)if(c!=d){
  int im[6]={ (swap?B:A)[a],(swap?B:A)[b],(swap?A:B)[c],(swap?A:B)[d] };
  for(int e=1;e<4;e++)for(int f=1;f<4;f++)if(e!=f)
   for(int u=0;u<16;u++)for(int v=0;v<16;v++){
    im[4]=span[(e<<4)|u];im[5]=span[(f<<4)|v];array<int,64> p;bool ok=true;
    for(int i=0;i<64;i++){int y=0;for(int j=0;j<6;j++)if(i>>j&1)y^=im[j];if(n[span[i]]!=n[y]){ok=false;break;}p[span[i]]=y;}
    if(ok)aut.push_back(p);
   }
 }
 cerr<<"base automorphisms "<<aut.size()<<endl;
 unordered_set<string> remaining;string tag;
 while(cin>>tag){if(tag!="PROFILE")return 1;string s;for(int i=0,x;i<64;i++){cin>>x;s+=char(x);}remaining.insert(s);}
 int start=remaining.size(),classes=0;map<int,int> hist;
 while(!remaining.empty()){
  string s=*remaining.begin();classes++;set<string> orbit;for(auto &p:aut){string t(64,0);for(int i=0;i<64;i++)t[p[i]]=s[i];orbit.insert(t);}
  int hit=0;for(auto &t:orbit)hit+=remaining.erase(t);hist[hit]++;
  if(hit!=(int)orbit.size()){cerr<<"incomplete orbit "<<hit<<" "<<orbit.size()<<endl;return 1;}
  cout<<"PROFILE";for(unsigned char c:*orbit.begin())cout<<" "<<(int)c;cout<<'\n';
 }
 cerr<<"input "<<start<<" classes "<<classes<<" orbit hist";for(auto [n,c]:hist)cerr<<" "<<n<<":"<<c;cerr<<endl;
}
