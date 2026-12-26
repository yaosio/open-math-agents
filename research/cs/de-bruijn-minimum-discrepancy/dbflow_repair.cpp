#include<bits/stdc++.h>
using namespace std;
struct Arc{int a,b,l,c;};
int main(int argc,char**argv){
 int V,E,L;cin>>V>>E>>L;
 vector<Arc> e(E);vector<vector<int>> lab(L),incident(V);
 for(int i=0;i<E;i++){auto &[a,b,l,c]=e[i];cin>>a>>b>>l>>c;lab[l].push_back(i);incident[a].push_back(l);incident[b].push_back(l);}
 for(auto &v:incident){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
 int nsteps=argc>1?atoi(argv[1]):2000000,epochs=argc>2?atoi(argv[2]):20;mt19937 rng(74159);
 vector<int> cur(L),bal(V),best;int global=INT_MAX;
 auto calc=[&](int from,int to,bool apply){int ids[4]={e[from].a,e[from].b,e[to].a,e[to].b};int d[4]={-1,1,1,-1};
    int dv=0;for(int i=0;i<4;i++){if(!d[i])continue;for(int j=i+1;j<4;j++)if(ids[i]==ids[j])d[i]+=d[j],d[j]=0;dv+=2*bal[ids[i]]*d[i]+d[i]*d[i];if(apply)bal[ids[i]]+=d[i];}return dv;};
 auto save=[&](int score){ofstream f("dbflow-best.txt");f<<score<<'\n';for(int i:cur)f<<i<<' ';f<<'\n';};
 for(int epoch=0;epoch<epochs;epoch++){
  fill(bal.begin(),bal.end(),0);
  for(int l=0;l<L;l++){int j=epoch&&rng()%100<90?best[l]:lab[l][rng()%lab[l].size()];cur[l]=j;bal[e[j].a]++;bal[e[j].b]--;}
  int sc=0;for(int b:bal)sc+=b*b;
  for(int it=0;it<nsteps;it++){
   int l=rng()%L;
   if(rng()%10<8){int v=rng()%V;for(int t=0;t<100&&(!bal[v]||incident[v].empty());t++)v=rng()%V;
      if(bal[v]&&!incident[v].empty())l=incident[v][rng()%incident[v].size()];}
   int from=cur[l],to=lab[l][rng()%lab[l].size()];if(from==to)continue;
   int ds=calc(from,to,false);
   double frac=(double)it/nsteps,T=1.5*pow(.06,frac); 
   if(ds<=0 || generate_canonical<double,32>(rng)<exp(-ds/T)){
     calc(from,to,true);cur[l]=to;sc+=ds;
     if(sc<global){
       global=sc;best=cur;save(sc);
       if(sc<=20||sc%10==0)cerr<<"epoch "<<epoch<<" iter "<<it<<" best "<<sc<<'\n';
       if(!sc)return 0;
     }
   }
  }
  cerr<<"end "<<epoch<<" score "<<sc<<" best "<<global<<'\n';
 }
}
