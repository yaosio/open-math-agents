#define main collect_main
#include "prefix_collect.cpp"
#undef main
// Degree-sign margin-preserving dependency multigraph switches.
// For each outgoing labeling, target rows are independent. Enumerate only
// distinct enabled-mask pairs per row, then compose their Cartesian product.
// This overcovers repeated identical literal rules safely for positive search.
struct Row{U m0,m1;uint16_t a0,a1;};
int main(int argc,char**argv){
 n=argc>8?atoi(argv[8]):7;L=51;N=1<<n;full=N==128?~U(0):(bit(N)-1);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 vector<pair<int,int>>A;ifstream f(argv[1]);int p,e;while(f>>p>>e)A.emplace_back(p,e);
 int m=A.size(),pc[7]={},ec[7]={};vector<pair<int,int>>base;
 for(auto[p,e]:A){pc[p/2]+=p%2;ec[e/2]+=e%2;base.emplace_back(p/2,e/2);}sort(base.begin(),base.end());
 set<vector<pair<int,int>>>S;S.insert(base);
 for(int a=0;a<m;a++)for(int b=a+1;b<m;b++){auto[i,j]=base[a];auto[k,l]=base[b];if(i==k||j==l||i==l||k==j)continue;auto z=base;z[a]={i,l};z[b]={k,j};sort(z.begin(),z.end());S.insert(z);}
 vector<vector<pair<int,int>>>topos(S.begin(),S.end());auto it=find(topos.begin(),topos.end(),base);swap(topos[0],*it);
 int begin=argc>2?atoi(argv[2]):0,end=argc>3?min((int)topos.size(),atoi(argv[3])):topos.size(),target=argc>4?atoi(argv[4]):51;
 int mode=argc>9?atoi(argv[9]):1; bool canonical=argc>10?atoi(argv[10]):true; bool anyStart=false;cout<<"topologies "<<topos.size()<<" range "<<begin<<" "<<end<<" complement margins "<<anyStart<<endl;
 int best=0;long long total=0;auto start=chrono::steady_clock::now();
 for(int ti=begin;ti<end;ti++){
  auto &A=topos[ti];vector<int>out[7],in[7];for(int a=0;a<m;a++){out[A[a].first].push_back(a);in[A[a].second].push_back(a);}
  unsigned outBits[7]={};for(int i=0;i<n;i++)for(int a:out[i])outBits[i]|=1u<<a;
  vector<unsigned>outLabels;auto signs=[&](auto&&self,int i,unsigned mask,int bad)->void{
   if(i==n){if(bad==(mode==1))outLabels.push_back(mask);return;}for(unsigned s=0;s<(1u<<out[i].size());s++){int extra=(s==0||s+1==(1u<<out[i].size()));if(bad+extra>(mode==1))continue; if(canonical){bool ok=true;for(int j=1;j<(int)out[i].size();j++)if(A[out[i][j-1]]==A[out[i][j]]&&(s>>(j-1)&1)&&!(s>>j&1)){ok=false;break;}if(!ok)continue;}
    unsigned z=mask;for(int j=0;j<(int)out[i].size();j++)if(s>>j&1)z|=1u<<out[i][j];self(self,i+1,z,bad+extra);}
  };signs(signs,0,0,0);vector<unsigned>choices[7];for(int i=0;i<n;i++)for(unsigned q=1;q<(1u<<in[i].size());q++)if(mode==2||q+1<(1u<<in[i].size()))choices[i].push_back(q);
  int local=0;long long tested=0;Mask graph{};Row cur[7];int goalD[128];
  int ib=argc>6?atoi(argv[6]):0,ie=argc>7?min((int)outLabels.size(),atoi(argv[7])):outLabels.size();cout<<"outgoing "<<outLabels.size()<<" range "<<ib<<" "<<ie<<endl;
  for(int oi=ib;oi<ie;oi++){unsigned label=outLabels[oi];
   vector<Row>rows[7];for(int i=0;i<n;i++){
    for(unsigned q:choices[i]){uint16_t r0=0,r1=0;for(int j=0;j<(int)in[i].size();j++){int a=in[i][j],p=2*A[a].first+(label>>a&1);(q>>j&1?r1:r0)|=1u<<p;}
     U m0=0,m1=0;for(int p=0;p<14;p++){if(r0>>p&1)m0|=T[p];if(r1>>p&1)m1|=T[p];}m0&=OLD[2*i];m1&=OLD[2*i+1];
     bool dup=false;for(auto r:rows[i])if(r.m0==m0&&r.m1==m1){dup=true;break;}if(!dup)rows[i].push_back({m0,m1,r0,r1});
    }
   }
   auto rec=[&](auto&&self,int i,int bad)->bool{
    if(i==n){if(bad!=(mode==2))return false;tested++;int d=distances(graph,0,goalD);local=max(local,d);if(d>best){best=d;cout<<"BEST "<<best<<" topology "<<ti<<" tested "<<tested<<endl;}
     if(d>=target){int g=0;while(goalD[g]!=d)g++;Node s;for(int i=0;i<n;i++){s.a[2*i]=cur[i].a0;s.a[2*i+1]=cur[i].a1;}output(s,g,d);return true;}return false;}
    for(auto r:rows[i]){int extra=(r.m0==0);if(bad+extra>(mode==2))continue;cur[i]=r;graph[2*i]=r.m0;graph[2*i+1]=r.m1;if(self(self,i+1,bad+extra))return true;}return false;
   };if(rec(rec,0,0))return 0;
   if((oi+1)%200==0)cout<<"OUTER "<<oi+1<<" tested "<<tested<<" best "<<local<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  }
  total+=tested;cout<<"topology "<<ti<<" tested "<<tested<<" best "<<local<<" total "<<total<<" globalbest "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"DONE topologies "<<begin<<" "<<end<<" tested "<<total<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
