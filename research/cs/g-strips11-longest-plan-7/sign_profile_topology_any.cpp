#define main collect_main
#include "prefix_collect.cpp"
#undef main
// Degree-sign margin-preserving dependency multigraph switches.
// For each outgoing labeling, target rows are independent. Enumerate only
// distinct enabled-mask pairs per row, then compose their Cartesian product.
// This overcovers repeated identical literal rules safely for positive search.
struct Row{U m0,m1;uint16_t a0,a1;};
int main(int argc,char**argv){
 n=7;L=51;N=128;full=~U(0);for(int p=0;p<14;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];
 vector<pair<int,int>>A;ifstream f(argv[1]);int p,e;while(f>>p>>e)A.emplace_back(p,e);
 int m=A.size(),pc[7]={},ec[7]={};vector<pair<int,int>>base;
 for(auto[p,e]:A){pc[p/2]+=p%2;ec[e/2]+=e%2;base.emplace_back(p/2,e/2);}sort(base.begin(),base.end());
 set<vector<pair<int,int>>>S;S.insert(base);
 for(int a=0;a<m;a++)for(int b=a+1;b<m;b++){auto[i,j]=base[a];auto[k,l]=base[b];if(i==k||j==l||i==l||k==j)continue;auto z=base;z[a]={i,l};z[b]={k,j};sort(z.begin(),z.end());S.insert(z);}
 vector<vector<pair<int,int>>>topos(S.begin(),S.end());auto it=find(topos.begin(),topos.end(),base);swap(topos[0],*it);
 int begin=argc>2?atoi(argv[2]):0,end=argc>3?min((int)topos.size(),atoi(argv[3])):topos.size(),target=argc>4?atoi(argv[4]):51;
 bool anyStart=argc>5&&atoi(argv[5]);cout<<"topologies "<<topos.size()<<" range "<<begin<<" "<<end<<" complement margins "<<anyStart<<endl;
 int best=0;long long total=0;auto start=chrono::steady_clock::now();
 for(int ti=begin;ti<end;ti++){
  auto &A=topos[ti];vector<int>out[7],in[7];for(int a=0;a<m;a++){out[A[a].first].push_back(a);in[A[a].second].push_back(a);}
  unsigned outBits[7]={};for(int i=0;i<7;i++)for(int a:out[i])outBits[i]|=1u<<a;
  vector<unsigned>outLabels;auto signs=[&](auto&&self,int i,unsigned mask)->void{
   if(i==7){outLabels.push_back(mask);return;}for(unsigned s=0;s<(1u<<out[i].size());s++)if(__builtin_popcount(s)==pc[i]||(anyStart&&__builtin_popcount(s)==(int)out[i].size()-pc[i])){
    unsigned z=mask;for(int j=0;j<(int)out[i].size();j++)if(s>>j&1)z|=1u<<out[i][j];self(self,i+1,z);}
  };signs(signs,0,0);vector<unsigned>choices[7][2];for(int i=0;i<7;i++)for(unsigned q=0;q<(1u<<in[i].size());q++){if(__builtin_popcount(q)==ec[i])choices[i][0].push_back(q);if(__builtin_popcount(q)==(int)in[i].size()-ec[i])choices[i][1].push_back(q);}
  int local=0;long long tested=0;Mask graph{};Row cur[7];int goalD[128];
  for(unsigned label:outLabels){
   vector<Row>rows[7];for(int i=0;i<7;i++){
    bool original=!anyStart||__builtin_popcount(label&outBits[i])==pc[i],complement=anyStart&&__builtin_popcount(label&outBits[i])==(int)out[i].size()-pc[i];
    for(int orient=0;orient<2;orient++)if((orient?complement:original)&&!(orient&&original&&2*ec[i]==(int)in[i].size()))for(unsigned q:choices[i][orient]){uint16_t r0=0,r1=0;for(int j=0;j<(int)in[i].size();j++){int a=in[i][j],p=2*A[a].first+(label>>a&1);(q>>j&1?r1:r0)|=1u<<p;}
     U m0=0,m1=0;for(int p=0;p<14;p++){if(r0>>p&1)m0|=T[p];if(r1>>p&1)m1|=T[p];}m0&=OLD[2*i];m1&=OLD[2*i+1];
     bool dup=false;for(auto r:rows[i])if(r.m0==m0&&r.m1==m1){dup=true;break;}if(!dup)rows[i].push_back({m0,m1,r0,r1});
    }
   }
   auto rec=[&](auto&&self,int i)->bool{
    if(i==7){tested++;int d=distances(graph,0,goalD);local=max(local,d);if(d>best){best=d;cout<<"BEST "<<best<<" topology "<<ti<<" tested "<<tested<<endl;}
     if(d>=target){int g=0;while(goalD[g]!=d)g++;Node s;for(int i=0;i<7;i++){s.a[2*i]=cur[i].a0;s.a[2*i+1]=cur[i].a1;}output(s,g,d);return true;}return false;}
    for(auto r:rows[i]){cur[i]=r;graph[2*i]=r.m0;graph[2*i+1]=r.m1;if(self(self,i+1))return true;}return false;
   };if(rec(rec,0))return 0;
  }
  total+=tested;cout<<"topology "<<ti<<" tested "<<tested<<" best "<<local<<" total "<<total<<" globalbest "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"DONE topologies "<<begin<<" "<<end<<" tested "<<total<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
