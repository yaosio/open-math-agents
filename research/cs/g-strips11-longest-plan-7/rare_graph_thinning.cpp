// Heuristic construction only. Sample graphs lacking any strong six-core,
// greedily thin reachability-preserving rules, then lengthen a selected pair
// through deletions of all guard literals supporting one short path edge.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint64_t;
using Rules=array<uint16_t,14>;using Mask=array<W,14>;
W T[14],OLD[14];U T6[12];int first(W x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
Mask graph(Rules const&a){Mask m{};for(int e=0;e<14;e++){unsigned q=a[e];while(q){int p=__builtin_ctz(q);q&=q-1;m[e]|=T[p]&OLD[e];}}return m;}
W step(W f,Mask const&g,bool rev=false){W z=0;for(int i=0;i<7;i++){int sh=1<<i;if(!rev)z|=((f&g[2*i])>>sh)|((f&g[2*i+1])<<sh);else z|=((f<<sh)&g[2*i])|((f>>sh)&g[2*i+1]);}return z;}
bool faceStrong(Mask const&g,int i,int s){W face=T[2*i+s];for(int r=0;r<2;r++){W f=W(1)<<(s?(1<<i):0),vis=f;while((f=step(f,g,r)&face&~vis))vis|=f;if(vis!=face)return false;}return true;}
// Any pivot with both faces strong suffices for the exact 46 upper bound.
bool excluded(Mask const&g){for(int i=0;i<7;i++)if(faceStrong(g,i,0)&&faceStrong(g,i,1))return true;return false;}
int distance(Mask const&g,int s,int t){W f=W(1)<<s,seen=f;int d=0;while(f){if(f>>t&1)return d;f=step(f,g)&~seen;seen|=f;d++;}return 255;}
tuple<int,int,int> diameter(Mask const&g,mt19937_64&r){int best=-1,sbest=0,tbest=0,count=0;for(int s=0;s<128;s++){W f=W(1)<<s,seen=f,last=f;int d=-1;while(f){last=f;f=step(f,g)&~seen;seen|=f;d++;}if(d>best){best=d;count=0;}if(d==best){while(last){int t=first(last);last&=last-1;if(r()%++count==0){sbest=s;tbest=t;}}}}return {best,sbest,tbest};}
bool preserves(Mask const&g,Mask const&h,int e){W q=g[e]&~h[e];while(q){int s=first(q);q&=q-1;if(distance(h,s,s^(1<<(e/2)))==255)return false;}return true;}
int rules(Rules const&a){int c=0;for(int e:a)c+=__builtin_popcount(e);return c;}
void writeans(Rules const&a,int s,int t,int d,string out){auto lit=[](int p){return string(p&1?"+":"-")+to_string(p/2+1);};auto bits=[](int x){string z;for(int i=0;i<7;i++)z+=char('0'+(x>>i&1));return z;};ofstream f(out);f<<"vars 7\n";for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(a[e]>>p&1)f<<"action "<<lit(p)<<" "<<lit(e)<<"\n";f<<"start "<<bits(s)<<"\ngoal "<<bits(t)<<"\n";cout<<"BEST "<<d<<" rules "<<rules(a)<<" start "<<s<<" goal "<<t<<endl;}
int main(int argc,char**argv){uint64_t seed=argc>1?stoull(argv[1]):1;int attempts=argc>2?atoi(argv[2]):20000;int cap=argc>3?atoi(argv[3]):240;double bias=argc>4?atof(argv[4]):.35;mt19937_64 r(seed);auto start=chrono::steady_clock::now();for(int p=0;p<14;p++)for(int x=0;x<128;x++)if((x>>(p/2)&1)==p%2)T[p]|=W(1)<<x;for(int e=0;e<14;e++)OLD[e]=T[e^1];
 int count=0,maxd=0,before=0,after=0;long long preserved=0,dele=0;
 for(int it=0;it<attempts;it++){if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>cap)break;
  Rules a{};for(int e=0;e<14;e++){if(r()%1000==0){a[e]=1<<(e^1);continue;}for(int i=0;i<7;i++)if(e/2!=i&&generate_canonical<double,53>(r)<bias)a[e]|=1<<(2*i+r()%2);}
  auto g=graph(a);if(excluded(g))continue;count++;before+=rules(a);
  // Random one-pass reachability-minimal thinning.
  vector<pair<int,int>> acts;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(a[e]>>p&1)acts.push_back({p,e});shuffle(acts.begin(),acts.end(),r);
  for(auto[p,e]:acts){Rules b=a;b[e]&=~(1<<p);auto h=graph(b);if(preserves(g,h,e)){a=b;g=h;preserved++;}}
  after+=rules(a);auto[d,s,t]=diameter(g,r);
  // Greedily remove every guard supporting an edge on a short path while
  // retaining reachability of the selected pair. A deletion never shortens it.
  for(int pass=0;pass<25&&d<51;pass++){vector<pair<int,uint16_t>> choices;int D[128],par[128];fill(D,D+128,-1);D[s]=0;queue<int>Q;Q.push(s);while(!Q.empty()&&D[t]<0){int u=Q.front();Q.pop();W z=step(W(1)<<u,g);while(z){int v=first(z);z&=z-1;if(D[v]<0){D[v]=D[u]+1;par[v]=u;Q.push(v);}}}
   if(D[t]<0)abort();for(int x=t;x!=s;x=par[x]){int u=par[x],i=__builtin_ctz(x^u),e=2*i+(x>>i&1);uint16_t b=0;for(int p=0;p<14;p++)if((a[e]>>p&1)&&(T[p]>>u&1))b|=1<<p;choices.push_back({e,b});}
   shuffle(choices.begin(),choices.end(),r);int bv=-1;Rules ba{};Mask bg{};
   for(auto[e,b]:choices){Rules h=a;h[e]&=~b;auto m=graph(h);int v=distance(m,s,t);if(v!=255&&v>bv){bv=v;ba=h;bg=m;}}
   if(bv<0)break;a=ba;g=bg;dele++;auto[dd,ss,tt]=diameter(g,r);d=dd;s=ss;t=tt;
  }
  if(d>maxd){maxd=d;writeans(a,s,t,d,"rare-thinning-best-"+to_string(seed)+".txt");if(d>=51){writeans(a,s,t,d,"answer-rare-thinning.txt");return 0;}}
  if(count%1000==0)cout<<"processed "<<count<<" sampled "<<it+1<<" max "<<maxd<<" average rules "<<(double)before/count<<" -> "<<(double)after/count<<" preserved "<<preserved<<" deleted "<<dele<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"UNKNOWN heuristic processed "<<count<<" max "<<maxd<<" avg before "<<(count?double(before)/count:0)<<" after "<<(count?double(after)/count:0)<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
