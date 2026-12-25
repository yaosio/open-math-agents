// One-monotone-pivot synthesis from a fixed arbitrary six-variable rule core.
// No search over guard disjunction: any shortest plan uses a single witness guard
// when it flips the pivot once; deleting its other guards preserves that plan.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
struct S{array<U,12> m;array<uint8_t,4096> d;array<uint8_t,64> f,b;array<uint8_t,40> bh{};int diam=0;int mask=0;bool strong=false;};
U T[12]{},OLD[12]{};
U step(U f,const array<U,12>&g,bool rev=false){U z=0;for(int i=0;i<6;i++){int k=1<<i;if(!rev)z|=((f&g[2*i])>>k)|((f&g[2*i+1])<<k);else z|=((f<<k)&g[2*i])|((f>>k)&g[2*i+1]);}return z;}
void dist(U s,const array<U,12>&g,uint8_t*d){fill(d,d+64,255);int l=0;U fr=s,seen=s;while(fr){U q=fr;while(q){int u=__builtin_ctzll(q);q&=q-1;d[u]=l;}fr=step(fr,g)&~seen;seen|=fr;l++;}}
string bits(int a,int n){string z;for(int i=0;i<n;i++)z+=char('0'+(a>>i&1));return z;}
string lit(int a){return string(a%2?"+":"-")+to_string(a/2+1);}
int main(int argc,char**argv){ifstream f(argv[1]);vector<pair<int,int>> A;int a,b;while(f>>a>>b)A.emplace_back(a,b);
 bool run=argc>2?atoi(argv[2]):0;int cap=argc>3?atoi(argv[3]):0;for(int p=0;p<12;p++)for(int u=0;u<64;u++)if((u>>(p/2)&1)==p%2)T[p]|=U(1)<<u;for(int e=0;e<12;e++)OLD[e]=T[e^1];
 auto start=chrono::steady_clock::now();array<U,12> base{};for(auto[p,e]:A)base[e]|=T[p]&OLD[e];
 int uncond=0;for(int e=0;e<12;e++)if(base[e]==OLD[e])uncond|=1<<e;
 vector<S> V;int strong=0,maxd=0,strongmax=0,strong37=0;
 for(int m=0;m<4096;m++){if(m&uncond)continue;S s{};s.m=base;s.mask=m;for(int e=0;e<12;e++)if(m>>e&1)s.m[e]=OLD[e];uint8_t d[64];dist(1,s.m,d);s.strong=all_of(d,d+64,[](int x){return x!=255;});if(s.strong){U f=1,seen=1;while((f=step(f,s.m,true)&~seen))seen|=f;s.strong=seen==~U(0);}
  if(s.strong)strong++;
  for(int i=0;i<64;i++){dist(U(1)<<i,s.m,s.d.data()+64*i);for(int j=0;j<64;j++){int d=s.d[64*i+j];if(d!=255){s.f[i]=max((int)s.f[i],d);s.b[j]=max((int)s.b[j],d);s.diam=max(s.diam,d);}}}
  if(s.strong){strongmax=max(strongmax,s.diam);strong37+=s.diam>=37;if(s.diam<37)continue;}else maxd=max(maxd,s.diam);if(true){for(int x:s.b)s.bh[x]++;for(int x=38;x>=0;x--)s.bh[x]+=s.bh[x+1];V.push_back(move(s));}
 }
 sort(V.begin(),V.end(),[](auto&a,auto&b){return a.diam>b.diam;});cout<<"slices "<<V.size()<<" strong "<<strong<<" strong max diameter "<<strongmax<<" strong >=37 "<<strong37<<" max nonstrong diameter "<<maxd<<" setup seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 long long pairs=0,ends=0;array<long long,80>hist{};for(auto&s:V){if(s.strong)continue;array<int,80> h{};for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(s.d[64*a+b]==255)h[s.f[a]+s.b[b]]++;
 for(int t=0;t<80;t++)hist[t]+=h[t];for(int i=78;i>=0;i--)h[i]+=h[i+1];
 for(auto&t:V){if(2*s.diam+t.diam<49)continue;int z=h[max(0,49-t.diam)];if(z){pairs++;ends+=z;}}
 }cout<<"twoflip eligible slice pairs "<<pairs<<" endpoint pairs "<<ends<<" setup+count seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;if(!run)return 0;
 uint16_t litmask[64];for(int u=0;u<64;u++){litmask[u]=1<<12;for(int i=0;i<6;i++)litmask[u]|=1<<(2*i+(u>>i&1));}
 long long tested=0,qual=0,failed=0;int actualbest=0;
 for(auto&s:V){if(s.strong)continue;for(auto&t:V){if(2*s.diam+t.diam<49)continue;
  for(int a=0;a<64;a++)for(int b=0;b<64;b++){if(s.d[64*a+b]!=255||s.f[a]+s.b[b]+t.diam<49)continue;tested++;
   uint16_t bad[13]{},good[13]{},pa=0,pb=0;for(int x=0;x<64;x++){if(s.d[64*a+x]!=255)pa|=litmask[x];if(s.d[64*x+b]!=255)pb|=litmask[x];}
   bool stop=false;for(int x=0;x<64&&!stop;x++){if(s.d[64*a+x]==255)continue;for(int y=0;y<64;y++){int p=s.d[64*a+x],q=t.d[64*x+y],r=s.d[64*y+b];if(q==255||r==255)continue;auto dest=litmask[y];uint16_t k=litmask[x];if(p+q+r+2<51){while(k){int j=__builtin_ctz(k);k&=k-1;bad[j]|=dest;} }else{while(k){int j=__builtin_ctz(k);k&=k-1;good[j]|=dest;}}}
    stop=true;uint16_t k=pa;while(k){int j=__builtin_ctz(k);k&=k-1;if((bad[j]&pb)!=pb){stop=false;break;}}}
   if(stop)continue;
   for(int p=0;p<13;p++){uint16_t possible=good[p]&~bad[p];while(possible){int q=__builtin_ctz(possible);possible&=possible-1;qual++;
    // ordinary full seven-variable BFS, not just exactly-two-flip distance
    array<int,128>D;D.fill(-1);queue<int> Q;D[a]=0;Q.push(a);while(!Q.empty()){int x=Q.front();Q.pop();int v=x>>6,u=x&63;const auto& G=v?t.m:s.m;
      for(int e=0;e<12;e++)if(G[e]>>u&1){int y=x^(1<<(e/2));if(D[y]<0){D[y]=D[x]+1;Q.push(y);}}
      int g=v?q:p;if(g==12||(u>>(g/2)&1)==g%2){int y=x^64;if(D[y]<0){D[y]=D[x]+1;Q.push(y);}}
    }
    assert(D[b]>=0);actualbest=max(actualbest,D[b]);if(D[b]>=51){cout<<"FOUND "<<D[b]<<" masks "<<s.mask<<" "<<t.mask<<" start "<<a<<" goal "<<b<<" guards "<<p<<" "<<q<<endl;ofstream o("answer-slice-twoflip.txt");o<<"vars 7"<<endl;for(auto[x,y]:A)o<<"action "<<lit(x)<<" "<<lit(y)<<endl;for(int e=0;e<12;e++){if(s.mask>>e&1)o<<"action -7 "<<lit(e)<<endl;if(t.mask>>e&1)o<<"action +7 "<<lit(e)<<endl;}o<<"action "<<(p==12?"-7":lit(p))<<" +7"<<endl<<"action "<<(q==12?"+7":lit(q))<<" -7"<<endl<<"start "<<bits(a,6)<<"0"<<endl<<"goal "<<bits(b,6)<<"0"<<endl;return 0;}failed++;
   }}
  }
 }}
 cout<<"EXACT no51 in fixed core with two-flip geodesic; endpoint pairs "<<tested<<" / "<<ends<<" two-flip qualifying guard pairs "<<qual<<" full BFS rejected "<<failed<<" max actual "<<actualbest<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
