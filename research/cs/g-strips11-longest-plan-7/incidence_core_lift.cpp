#define main prefix_main
#include "prefix_collect.cpp"
#undef main
long long nodes=0,centers=0;int best=0;
int center(Mask const&g,int threshold,int&source){U pending=full,covered[128]{};int b=0;while(pending){int s=first(pending);U f=bit(s),seen=f;int d=0;while((f=step(f,g)&~seen)){seen|=f;d++;}centers++;b=max(b,d);if(d>=threshold){source=s;return d;}int cap=threshold-1-d;U back=bit(s),bf=back;for(int t=0;t<cap;t++){bf=step(bf,g,true)&~back;if(!bf)break;back|=bf;}U cut=pending&seen&back;if(pop(seen)>=N-threshold)cut=pending&back;else{U q=pending&back&~cut;while(q){int x=first(q);q&=q-1;covered[x]|=seen;if(pop(covered[x])>=N-threshold||(covered[x]&bit(x)))cut|=bit(x);}}pending&=~cut;}return b;}
int main(int argc,char**argv){
 n=7;N=128;L=51;full=~U(0);for(int u=0;u<N;u++)for(int p=0;p<14;p++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];
 ifstream f(argv[1]);int G;f>>G;auto t=chrono::steady_clock::now();
 for(int i=0;i<G;i++){int r,k;f>>r>>k;Node a;while(k--){int p,e;f>>p>>e;add(a,p,e);}
  int ds[14];iota(ds,ds+14,0);auto root=[&](int x){while(ds[x]!=x)x=ds[x];return x;};
  for(int e=0;e<2*r;e++){unsigned q=a.a[e]&~(1u<<(e^1));while(q){int p=__builtin_ctz(q);q&=q-1;ds[root(p)]=root(e);}}
  vector<pair<int,unsigned>>O;for(int p=0;p<2*r;p++){unsigned E=0;for(int e=0;e<2*r;e++)if(root(p)==root(e)&&!(a.a[e]>>(e^1)&1))E|=1u<<e;for(unsigned z=E;;z=(z-1)&E){O.emplace_back(p,z);if(!z)break;}}
  auto rec=[&](auto&&self,Node cur,int v,int low)->bool{
   if(v==7){nodes++;Mask M=masks(cur);int s=-1,d=center(M,best+1,s);if(d>best){best=d;int D[128],g=0;int q=distances(M,s,D);while(D[g]!=q)g++;cout<<"BEST "<<q<<" guide "<<i<<" node "<<nodes<<endl;if(q>=51){Node out;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(cur.a[e]>>p&1)add(out,p^(s>>(p/2)&1),e^(s>>(e/2)&1));output(out,g^s,q);return true;}}return false;}
   for(int j=low;j<(int)O.size();j++){auto[p,z]=O[j];Node x=cur;add(x,p,2*v+1);add(x,2*v+1,2*v);while(z){int e=__builtin_ctz(z);z&=z-1;add(x,2*v+1,e);}if(self(self,x,v+1,j))return true;}return false;
  };
  long long o=nodes;if(rec(rec,a,r,0))return 0;cout<<"GUIDE "<<i<<" core "<<r<<" options "<<O.size()<<" nodes "<<nodes-o<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"DONE guides "<<G<<" candidate graphs "<<nodes<<" centers "<<centers<<" best "<<best<<endl;
}
