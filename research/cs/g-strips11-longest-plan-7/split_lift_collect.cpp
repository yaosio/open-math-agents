// Structured variable-splitting lift of the published/board n=6 optimum.
// Split one key into two independently gated copies; distribute its incoming
// and outgoing actions between the copies and test small directed couplings.
// A symmetric copy swap eliminates duplicate assignments.
#include <bits/stdc++.h>
using namespace std; using U=__uint128_t;using Act=pair<int,int>;
U truth[14],emask[14][14];long long evaluated=0;int best=0;std::set<std::string> high;
int flip(Act a){return a.second/2;}
string strlit(int a){return string(a%2?"+":"-")+to_string(a/2+1);}
void save(const vector<Act>&a,int start,int goal,int d){
  if(d<=best)return;
  best=d;cout<<"BEST "<<d<<" start "<<start<<" goal "<<goal<<" actions "<<a.size()<<" tested "<<evaluated<<endl;
  for(auto [p,e]:a)cout<<strlit(p)<<">"<<strlit(e)<<" ";cout<<endl;
  if(d>=51){ofstream f("answer-split-seeds.txt");f<<"vars 7\n";for(auto[p,e]:a)f<<"action "<<strlit(p)<<" "<<strlit(e)<<"\n";f<<"start ";for(int i=0;i<7;i++)f<<(start>>i&1);f<<"\ngoal ";for(int i=0;i<7;i++)f<<(goal>>i&1);f<<"\n";exit(0);}
}
int gd(vector<Act> const&a,int st,int goal){U masks[14]={};for(auto[p,e]:a)masks[e]|=emask[p][e];U fr=U(1)<<st,seen=fr;int d=0;while(true){if((fr>>goal)&1)return d;U nx=0;for(int i=0;i<7;i++){int z=1<<i;nx|=(fr&masks[2*i])>>z;nx|=(fr&masks[2*i+1])<<z;}nx&=~seen;if(!nx)return -1;seen|=nx;fr=nx;d++;}}
void retain(vector<Act>a,int start,int g,int d){
 for(int i=0;i<(int)a.size();){auto b=a;b.erase(b.begin()+i);int dd=gd(b,start,g);if(dd>=d){a=b;d=dd;}else i++;}
 for(auto &[p,e]:a){p^=(start>>(p/2)&1);e^=(start>>(e/2)&1);}
 sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());string k;for(auto[p,e]:a){k+=char(1+p);k+=char(1+e);}high.insert(k);
}
void check(const vector<Act>&a,int sp=0){U masks[14]={};for(auto[p,e]:a)masks[e]|=emask[p][e];for(int start:{0,64,(1<<sp),(1<<sp)|64}){U fr=U(1)<<start,seen=fr;int depth=0;while(true){U nx=0;for(int i=0;i<7;i++){int z=1<<i;nx|=(fr&masks[2*i])>>z;nx|=(fr&masks[2*i+1])<<z;}nx&=~seen;if(!nx)break;seen|=nx;fr=nx;depth++;}evaluated++;if(depth>=49 || depth>best){int g=0;while(((fr>>g)&1)==0)g++;if(depth>=49)retain(a,start,g,depth);save(a,start,g,depth);}}}
int lit(const string&s){return 2*(stoi(s.substr(1))-1)+(s[0]=='+');}
int main(){
 for(int p=0;p<14;p++)for(int s=0;s<128;s++)if((s>>(p/2)&1)==(p%2))truth[p]|=U(1)<<s;
 for(int p=0;p<14;p++)for(int e=0;e<14;e++)emask[p][e]=truth[p]&truth[e^1];
 ifstream f("lift-seeds.txt");string line;int idx=0;
 while(getline(f,line)){
  istringstream ss(line);int seedval;ss>>seedval;vector<Act>base;string w;while(ss>>w){auto p=w.find(',');base.emplace_back(stoi(w.substr(0,p)),stoi(w.substr(p+1)));}
  bool has_self=false;for(auto[p,e]:base)if(p/2==e/2)has_self=true;
  if(has_self){cout<<"skip self-action seed "<<idx++<<endl;continue;}
  cout<<"SEED "<<idx++<<" val "<<seedval<<endl;
 for(int sp=0;sp<6;sp++){
   vector<pair<int,bool>>slots;for(int j=0;j<(int)base.size();j++){
     if(base[j].first/2==sp)slots.emplace_back(j,false);
     if(base[j].second/2==sp)slots.emplace_back(j,true);}
   vector<Act> links;for(int p:{2*sp,2*sp+1})for(int e:{12,13}){links.emplace_back(p,e);links.emplace_back(e,p);}
   int lim=1;for(auto _ :slots)lim*=3;
   for(int asn=0;asn<lim;asn++){
    int z=asn;bool canonical=true,decided=false;vector<Act>a=base;
    for(int i=0;i<(int)slots.size();i++,z/=3){
     int choice=z%3;if(!decided&&choice!=2){decided=true;if(choice==1){canonical=false;break;}}
     if(choice){auto[j,to]=slots[i];Act b=base[j];int &v=to?b.second:b.first;v=12+(v%2);
       if(choice==1)a[j]=b;else a.push_back(b);}
    }
    if(!canonical)continue;
    for(int m=1;m<256;m++){
      int k=__builtin_popcount((unsigned)m);if(k>5)continue;
      vector<Act>b=a;for(int i=0;i<8;i++)if(m>>i&1)b.push_back(links[i]);
      // At least one action affecting each split half. This is only a family
      // search, not claimed to capture every possible lift.
      check(b,sp);
    }
   }
   cout<<"SPLIT "<<sp+1<<" slots "<<slots.size()<<" evaluated "<<evaluated<<" best "<<best<<endl;
 }
 }
 ofstream f2("lift-high49.txt");for(auto&k:high){for(int i=0;i<(int)k.size();i+=2)f2<<int(k[i]-1)<<","<<int(k[i+1]-1)<<" ";f2<<"\n";}cout<<"HIGH MINIMAL "<<high.size()<<endl;
 cout<<"DONE "<<evaluated<<" best "<<best<<endl;
}
