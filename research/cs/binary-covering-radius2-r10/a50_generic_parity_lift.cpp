#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int P[50],dim,M,need;
vector<U> pairmask[1024];U row[50],part,diff[50],chars[1024];vector<int>freev,order;
int best;U bestbits;long long nodes,solutions;int id;int pc(U x){return __builtin_popcountll(x);}
bool add(U r){U z=r&((1ULL<<50)-1);while(z){int k=63-__builtin_clzll(z);if(row[k])r^=row[k],z=r&((1ULL<<50)-1);else{row[k]=r;return true;}}return !(r>>50);}
U complete(U v){for(int i=0;i<50;i++)if(row[i] && ((pc(row[i]&v)&1)!=int(row[i]>>50&1)))v^=1ULL<<i;return v;}
int score(U bits,int cap){int s=0;for(int d:order){int n=0;for(U p:pairmask[d])n+=pc(p&bits)&1;int m=pairmask[d].size()-n;s+=max(0,need-n)+max(0,need-(d==0)-m);if(s>=cap)return s;}for(int u=0;u<M;u++){int n=pc(bits^chars[u]);s+=max(0,16-n)+max(0,n-34);if(s>=cap)return s;}return s;}
void out(const char* tag,U x){cout<<tag<<" "<<id<<" score "<<best<<" free "<<freev.size()<<" nodes "<<nodes<<" ";for(int i=0;i<50;i++)cout<<(P[i]|(int(x>>i&1)<<dim))<<",";cout<<endl;}
void rec(int i,U x){if(i==(int)freev.size()){nodes++;int s=score(x,max(1,best));if(s<best){best=s;bestbits=x;}if(s==0){solutions++;out("LIFT",x);}return;}rec(i+1,x);rec(i+1,x^diff[i]);}
int main(int argc,char**argv){dim=atoi(argv[1]);M=1<<dim;need=1<<(9-dim);id=0;int invalid=0,incons=0,cap=0,okn=0;long long total=0,soltotal=0;int bestall=1e9;
 while(cin>>P[0]){for(int i=1;i<50;i++)cin>>P[i];int z=P[0];for(int&i:P)i^=z;
 for(int i=0;i<M;i++)pairmask[i].clear();fill(row,row+50,0);
 for(int i=0;i<50;i++)for(int j=0;j<i;j++)pairmask[P[i]^P[j]].push_back((1ULL<<i)|(1ULL<<j));
 bool ok=true;for(int d=0;d<M;d++)if(pairmask[d].size()<2*need-(d==0))ok=false;
 for(int u=1;u<M&&ok;u++){int n=0;for(int p:P)n+=__builtin_parity(u&p);if(n<16||n>34)ok=false;}
 if(!ok){invalid++;id++;continue;}
 for(int d=0;d<M;d++)if(pairmask[d].size()==2*need-(d==0)){U r=0;for(U p:pairmask[d])r^=p;if(!add(r|(U(need&1)<<50))){ok=false;break;}}
 if(!ok){incons++;id++;continue;}
 // global affine shear fixes bit at 0 and at dim independent points.
 add(1);set<int>span{0};for(int i=1;i<50;i++)if(!span.count(P[i])){vector<int>S(span.begin(),span.end());for(int v:S)span.insert(v^P[i]);ok &= add(1ULL<<i);}
 if(!ok){incons++;id++;continue;} if(span.size()!=M){cerr<<"rank problem\n";return 2;}
 freev.clear();for(int i=0;i<50;i++)if(!row[i])freev.push_back(i);
 if(freev.size()>24){cerr<<id<<" too many free "<<freev.size()<<"\n";cap++;id++;continue;}
 part=complete(0);for(int i=0;i<(int)freev.size();i++)diff[i]=part^complete(1ULL<<freev[i]);
 order.clear();for(int d=0;d<M;d++)order.push_back(d);sort(order.begin(),order.end(),[](int a,int b){return pairmask[a].size()<pairmask[b].size();});
 for(int u=0;u<M;u++){chars[u]=0;for(int i=0;i<50;i++)if(__builtin_parity(u&P[i]))chars[u]|=1ULL<<i;}
 best=1e9;nodes=solutions=0;rec(0,part);total+=nodes;soltotal+=solutions;okn++;
 if(best<bestall){bestall=best;cerr<<"new best "<<best<<" id "<<id<<" free "<<freev.size()<<"\n";}
 out("BEST",bestbits);id++;
 }
 cerr<<"profiles "<<id<<" invalid "<<invalid<<" inconsistent "<<incons<<" cap "<<cap<<" explored "<<okn<<" nodes "<<total<<" solutions "<<soltotal<<" best "<<bestall<<"\n";
}
