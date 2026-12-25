#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using Act=pair<int,int>;
U truth[14],emask[14][14];using Acts=vector<Act>;
pair<int,int> bfs(const Acts&a,int start=0){U masks[14]={};for(auto[p,e]:a)masks[e]|=emask[p][e];U fr=U(1)<<start,seen=fr;int d=0;while(true){U nx=0;for(int i=0;i<7;i++){int z=1<<i;nx|=(fr&masks[2*i])>>z;nx|=(fr&masks[2*i+1])<<z;}nx&=~seen;if(!nx)break;seen|=nx;fr=nx;d++;}int g=0;while(((fr>>g)&1)==0)g++;return {d,g};}
int dist(const Acts&a,int goal){U masks[14]={};for(auto[p,e]:a)masks[e]|=emask[p][e];U fr=1,seen=1;int d=0;while(true){if((fr>>goal)&1)return d;U nx=0;for(int i=0;i<6;i++){int z=1<<i;nx|=(fr&masks[2*i])>>z;nx|=(fr&masks[2*i+1])<<z;}nx&=~seen;if(!nx)return -1;seen|=nx;fr=nx;d++;}}
string key(Acts a){sort(a.begin(),a.end());string k;for(auto[p,e]:a){k+=char(1+p);k+=char(1+e);}return k;}
string canon(const Acts&a){array<int,6> perm{0,1,2,3,4,5};string best;do{Acts b;for(auto[p,e]:a)b.push_back({2*perm[p/2]+p%2,2*perm[e/2]+e%2});auto k=key(b);if(best.empty()||k<best)best=k;}while(next_permutation(perm.begin(),perm.end()));return best;}
Acts decode(string k){Acts a;for(int j=0;j<(int)k.size();j+=2)a.push_back({k[j]-1,k[j+1]-1});return a;}
Acts reverse_norm(const Acts&a,int goal){Acts b;for(auto[p,e]:a){int q=(p/2==e/2)?p^1:p;int f=e^1;b.push_back({q^((goal>>(q/2))&1),f^((goal>>(f/2))&1)});}return b;}
int lit(string s){return 2*(stoi(s.substr(1))-1)+(s[0]=='+');}
int main(){for(int p=0;p<14;p++)for(int s=0;s<128;s++)if((s>>(p/2)&1)==(p%2))truth[p]|=U(1)<<s;for(int p=0;p<14;p++)for(int e=0;e<14;e++)emask[p][e]=truth[p]&truth[e^1];
string buf="+1>+2 +2>+1 +2>+3 +3>+4 +4>+3 +4>+5 +5>+4 +5>+6 +6>+3 -1>-5 -5>-1 -2>-4 -3>-2 -4>-3 -4>-5 -5>-4 +2>-6 -6>+1";istringstream ss(buf);Acts a;string w;while(ss>>w){auto p=w.find('>');a.push_back({lit(w.substr(0,p)),lit(w.substr(p+1))});}
map<int,int> hist;map<string,int> near;
auto keep=[&](Acts b){
 auto[d,g]=bfs(b);hist[d]++;if(d<35)return;
 for(int i=0;i<(int)b.size();){Acts c=b;c.erase(c.begin()+i);int k=dist(c,g);if(k>=d){b=c;d=k;}else i++;}
 for(Acts c:{b,reverse_norm(b,g)}){auto k=canon(c);auto[dd,gg]=bfs(c);near[k]=max(near[k],dd);}
};
keep(a);for(int i=0;i<(int)a.size();i++){Acts b=a;b.erase(b.begin()+i);keep(b);for(int p=0;p<12;p++)for(int e=0;e<12;e++)if(p!=e&&find(b.begin(),b.end(),Act(p,e))==b.end()){Acts c=b;c.push_back({p,e});keep(c);}}
for(int p=0;p<12;p++)for(int e=0;e<12;e++)if(p!=e&&find(a.begin(),a.end(),Act(p,e))==a.end()){Acts c=a;c.push_back({p,e});keep(c);}
map<int,int> hist2;ofstream f("lift-seeds.txt");for(auto[k,d]:near){hist2[d]++;auto b=decode(k);f<<d;for(auto[p,e]:b)f<<" "<<p<<","<<e;f<<"\n";}
cout<<"all raw";for(auto[d,c]:hist)cout<<" "<<d<<":"<<c;cout<<"\ncanonical minimal seed count "<<near.size()<<"\n";for(auto[d,c]:hist2)cout<<d<<":"<<c<<" ";cout<<endl;
}
