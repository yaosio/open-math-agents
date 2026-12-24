#define main fast_search_main
#include "fast_search.cpp"
#undef main
long long tries=0,checked=0;
bool investigate(const P&p,int budget,int lo,int hi,ProjWitness*w){
 auto D=ideals(p,p.b,min(hi,p.k-1));auto Uu=ideals(p,p.a,min(hi,p.n-p.k));
 for(int s=lo;s<=hi&&s<p.n;s++)for(int d=0;d<=s;d++){
  int u=s-d,nn=p.n-s,kk=p.k-d;if(d>=int(D.size())||u>=int(Uu.size()))continue;
  int ub=table[nn][min(kk,nn+1-kk)-1];if(ub+s<=budget)continue;
  for(U l:D[d])for(U h:Uu[u]){
   if(l&h)continue;tries++;
   int c=0;for(U z=l;z;z&=z-1)c+=!(p.a[low(z)]&~h);
   for(U z=h;z;z&=z-1)c+=!(p.b[low(z)]&~l);
   if(ub+c<=budget)continue;
   U S=p.full()&~(l|h);checked++;
   int v=known(p.induced(S,kk));if(v>=0&&v+c>budget){*w={l,h,c,v};return true;}
  }
 }
 return false;
}
int main(int argc,char**argv){load("oracle.bin");loadSym();loadForward();
 ifstream in("weighted-graph-sample.txt");int sid,id,n,k,b,g,x;int rows=0,parents=0,groups=0,hit=0,hg=0,nobase=0,ng=0;auto start=chrono::steady_clock::now();
 int maxDel=argc>1?stoi(argv[1]):7,rate=argc>2?stoi(argv[2]):4;
 while(in>>sid>>id>>n>>k>>b>>g){P p;p.n=n;p.k=k;int e=0;for(int i=0;i<n;i++){in>>x;p.a[i]=x;e+=pc(p.a[i]);}p.transpose();rows++;
  if(rows%rate||n<8||e<8)continue;
  parents++;groups+=g;ProjWitness w{};
  if(investigate(p,b,5,maxDel,&w)){hit++;hg+=g;bool baseline=proj(p,b,4);if(!baseline){nobase++;ng+=g;}cout<<"hit "<<sid<<" "<<id<<" "<<n<<" "<<k<<" "<<b<<" "<<g<<" "<<w.D<<" "<<w.U<<" "<<w.c<<" "<<w.v<<" baseline "<<baseline<<endl;}
 }
 cout<<"parents "<<parents<<" groups "<<groups<<" hits "<<hit<<" groupSaved "<<hg<<" additional "<<nobase<<" additional groups "<<ng<<" tries "<<tries<<" checked "<<checked<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
