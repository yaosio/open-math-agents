#define main collect_main
#include "prefix_collect.cpp"
#undef main
inline U step7(U f,Mask const&m){
 return ((f&m[0])>>1)|((f&m[1])<<1)|((f&m[2])>>2)|((f&m[3])<<2)|((f&m[4])>>4)|((f&m[5])<<4)|((f&m[6])>>8)|((f&m[7])<<8)|((f&m[8])>>16)|((f&m[9])<<16)|((f&m[10])>>32)|((f&m[11])<<32)|((f&m[12])>>64)|((f&m[13])<<64);
}
int eccentricity(Mask const&m){U fr=1,seen=1;int t=0;if(n==7){while((fr=step7(fr,m)&~seen)){seen|=fr;t++;}}else{while((fr=step(fr,m)&~seen)){seen|=fr;t++;}}return t;}
struct Row{U m0,m1;uint16_t a0,a1;};
struct Layer{int idx;vector<Row> rows;vector<vector<int>> nxt;vector<long long> count;};
int main(int argc,char**argv){
 ifstream f(argv[1]);long long total;f>>n>>total;N=1<<n;L=argc>4?atoi(argv[4]):51;full=N==128?~U(0):(bit(N)-1);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 vector<Layer>A(n+1);
 for(int l=0;l<n;l++){int rs,ss;f>>A[l].idx>>rs>>ss;A[l].rows.resize(rs);A[l].nxt.assign(ss,vector<int>(rs));A[l].count.resize(ss);
 for(auto&r:A[l].rows){uint64_t a,b,c,d;f>>a>>b>>c>>d>>r.a0>>r.a1;r.m0=U(a)|(U(b)<<64);r.m1=U(c)|(U(d)<<64);}
 for(auto&v:A[l].nxt)for(auto&k:v)f>>k; for(auto&c:A[l].count)f>>c;}
 A[n].count={1}; // all surviving terminal states have full balanced coverage
 long long lo=argc>2?atoll(argv[2]):0,hi=argc>3?min(atoll(argv[3]),total):total,checked=0;int best=0,D[128];Mask graph{};Node node;
 auto start=chrono::steady_clock::now();
 auto rec=[&](auto&&self,int j,int s,long long a,long long b)->bool{
  if(a>=b)return false;
  if(j==n){checked++;int d=eccentricity(graph);if(d>best){best=d;cout<<"BEST "<<best<<" checked "<<checked<<endl;}if(d>=L){assert(distances(graph,0,D)==d);int g=0;while(D[g]!=d)g++;output(node,g,d);return true;}return false;}
  auto&z=A[j];int idx=z.idx;long long pos=0;
  for(int i=0;i<(int)z.rows.size();i++){int k=z.nxt[s][i];if(k<0)continue;long long c=A[j+1].count[k];if(pos+c<=a){pos+=c;continue;}if(pos>=b)break;auto r=z.rows[i];graph[2*idx]=r.m0;graph[2*idx+1]=r.m1;node.a[2*idx]=r.a0;node.a[2*idx+1]=r.a1;
   if(self(self,j+1,k,max(0LL,a-pos),min(c,b-pos)))return true;pos+=c;}
  return false;
 };
 if(rec(rec,0,0,lo,hi))return 0;cout<<"DONE unique graphs "<<checked<<" range "<<lo<<" "<<hi<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;assert(checked==hi-lo);
}
