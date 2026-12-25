#define main collect_main
#include "prefix_collect.cpp"
#undef main
// Retain the directed multigraph of rule dependencies and each variable's
// incoming/outgoing positive-sign count. Enumerate combinations, not arbitrary
// planning graphs. A double arc is canonicalized by literal-effect pair order.
int main(int argc,char**argv){
 n=7;L=51;N=128;full=~U(0);for(int p=0;p<14;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];
 vector<pair<int,int>>A;ifstream f(argv[1]);int p,e;while(f>>p>>e)A.emplace_back(p,e);int m=A.size(),pc[7]={},ec[7]={};vector<int>out[7],in[7];
 for(int a=0;a<m;a++){auto[p,e]=A[a];out[p/2].push_back(a);in[e/2].push_back(a);pc[p/2]+=p%2;ec[e/2]+=e%2;}
 vector<unsigned>O,I;
 auto enumSigns=[&](auto&&self,vector<int>*groups,int*count,int i,unsigned mask,vector<unsigned>&res)->void{
  if(i==7){res.push_back(mask);return;}for(unsigned s=0;s<(1u<<groups[i].size());s++)if(__builtin_popcount(s)==count[i]){
   unsigned z=mask;for(int j=0;j<(int)groups[i].size();j++)if(s>>j&1)z|=1u<<groups[i][j];self(self,groups,count,i+1,z,res);}
 };
 enumSigns(enumSigns,out,pc,0,0,O);enumSigns(enumSigns,in,ec,0,0,I);
 cout<<"profiles "<<O.size()<<" "<<I.size()<<" ordered total "<<(long long)O.size()*I.size()<<endl;
 vector<pair<int,int>>same;for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)if(A[a].first/2==A[b].first/2&&A[a].second/2==A[b].second/2)same.emplace_back(a,b);
 bool allstarts=argc>2&&atoi(argv[2]);int begin=argc>3?atoi(argv[3]):0,end=argc>4?min((int)O.size(),atoi(argv[4])):O.size();int best=0;long long tested=0,landmark=0,starts=0;auto start=chrono::steady_clock::now();
 for(int oi=begin;oi<end;oi++)for(auto q:I){unsigned p=O[oi];bool ok=true;for(auto[a,b]:same){int aa=2*(p>>a&1)+(q>>a&1),bb=2*(p>>b&1)+(q>>b&1);if(aa>=bb){ok=false;break;}}if(!ok)continue;
  Node s;for(int a=0;a<m;a++)add(s,2*(A[a].first/2)+(p>>a&1),2*(A[a].second/2)+(q>>a&1));
  tested++;auto graph=masks(s);int D[128],R[128],ecc=distances(graph,0,D);starts++;
  auto consider=[&](int st,int d){if(d>best){best=d;cout<<"BEST "<<d<<" start "<<st<<" tested "<<tested<<endl;}if(d<L)return false;int g=0;while(D[g]!=d)g++;Node norm;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(s.a[e]>>p&1)add(norm,p^(st>>(p/2)&1),e^(st>>(e/2)&1));output(norm,g^st,d);return true;};
  if(consider(0,ecc))return 0;
  if(!allstarts)continue;
  // If every vertex can travel via 0, triangle inequality bounds all pairs.
  int rev=distances(graph,0,R,true);bool fullBoth=true;for(int u=0;u<128;u++)if(D[u]==255||R[u]==255){fullBoth=false;break;}
  if(fullBoth&&ecc+rev<L){landmark++;continue;}
  bool all=true;for(int u=0;u<128;u++)if(D[u]==255){all=false;break;}
  for(int st=1;st<128;st++){
   // If st can reach landmark 0, any goal reachable from 0 has a
   // route <= R[st]+ecc. If 0 reaches all vertices this suffices.
   if(all&&R[st]!=255&&R[st]+ecc<L)continue;
   int DD[128],v=distances(graph,st,DD);starts++;if(v>=L||v>best){copy(DD,DD+128,D);if(consider(st,v))return 0;}
  }
 }
 cout<<"DONE tested "<<tested<<" starts "<<starts<<" landmark "<<landmark<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
