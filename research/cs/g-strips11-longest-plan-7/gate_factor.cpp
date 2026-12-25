// Structured variable-splitting lift of the published/board n=6 optimum.
// Split one key into two independently gated copies; distribute its incoming
// and outgoing actions between the copies and test small directed couplings.
// A symmetric copy swap eliminates duplicate assignments.
#include <bits/stdc++.h>
using namespace std; using U=__uint128_t;using Act=pair<int,int>;
U truth[14],emask[14][14];long long evaluated=0;int best=0;
int flip(Act a){return a.second/2;}
string strlit(int a){return string(a%2?"+":"-")+to_string(a/2+1);}
void save(const vector<Act>&a,int start,int goal,int d){
  if(d<=best)return;
  best=d;cout<<"BEST "<<d<<" start "<<start<<" goal "<<goal<<" actions "<<a.size()<<" tested "<<evaluated<<endl;
  for(auto [p,e]:a)cout<<strlit(p)<<">"<<strlit(e)<<" ";cout<<endl;
  if(d>=51){ofstream f("answer-gates.txt");f<<"vars 7\n";for(auto[p,e]:a)f<<"action "<<strlit(p)<<" "<<strlit(e)<<"\n";f<<"start ";for(int i=0;i<7;i++)f<<(start>>i&1);f<<"\ngoal ";for(int i=0;i<7;i++)f<<(goal>>i&1);f<<"\n";exit(0);}
}
void check(const vector<Act>&a,int sp=0){U masks[14]={};for(auto[p,e]:a)masks[e]|=emask[p][e];for(int start:{0,64,(1<<sp),(1<<sp)|64}){U fr=U(1)<<start,seen=fr;int depth=0;while(true){U nx=0;for(int i=0;i<7;i++){int z=1<<i;nx|=(fr&masks[2*i])>>z;nx|=(fr&masks[2*i+1])<<z;}nx&=~seen;if(!nx)break;seen|=nx;fr=nx;depth++;}evaluated++;if(depth>best){int g=0;while(((fr>>g)&1)==0)g++;save(a,start,g,depth);}}}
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
 // All nonempty rectangles I x O in the six-variable literal graph.
 struct Rect { int in,out; unsigned removed; };
 vector<Rect> rects;
 int outgoing[12]={};
 for(auto[p,e]:base)outgoing[p]|=1<<e;
 for(int ins=1;ins<4096;ins++){
   int outs=4095;for(int p=0;p<12;p++)if(ins>>p&1)outs&=outgoing[p];
   for(int os=outs;os;os=(os-1)&outs){
     unsigned r=0;for(int j=0;j<(int)base.size();j++)if((ins>>base[j].first&1)&&(os>>base[j].second&1))r|=1u<<j;
     rects.push_back({ins,os,r});
   }
 }
 cout<<"RECTANGLES "<<rects.size()<<endl;
 for(int i=0;i<(int)rects.size();i++)for(int j=i;j<(int)rects.size();j++){
   auto x=rects[i],y=rects[j];vector<Act>a;unsigned removed=x.removed|y.removed;
   for(int k=0;k<(int)base.size();k++)if(!(removed>>k&1))a.push_back(base[k]);
   for(auto[r,w]:{pair<Rect,int>{x,12},{y,13}}){
     for(int p=0;p<12;p++)if(r.in>>p&1)a.push_back({p,w});
     for(int e=0;e<12;e++)if(r.out>>e&1)a.push_back({w,e});
   }
   check(a,0);
 }
 cout<<"GATE SEED "<<idx-1<<" evaluated "<<evaluated<<" best "<<best<<endl;
 }
 cout<<"DONE "<<evaluated<<" best "<<best<<endl;
}
