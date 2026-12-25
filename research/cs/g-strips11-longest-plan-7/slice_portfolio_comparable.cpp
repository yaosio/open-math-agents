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
 vector<S> V;int strong=0,maxd=0,actually_tested=0;bool strongMask[4096]{};
 for(int m=0;m<4096;m++){if(m&uncond)continue;
 bool known=false;for(int q=m;q;q&=q-1)if(strongMask[m^(q&-q)]){known=true;break;}
 if(known){strongMask[m]=true;strong++;continue;}actually_tested++;S s{};s.m=base;s.mask=m;for(int e=0;e<12;e++)if(m>>e&1)s.m[e]=OLD[e];uint8_t d[64];dist(1,s.m,d);s.strong=all_of(d,d+64,[](int x){return x!=255;});if(s.strong){U f=1,seen=1;while((f=step(f,s.m,true)&~seen))seen|=f;s.strong=seen==~U(0);}
  if(s.strong){strongMask[m]=true;strong++;continue;} // any strongly-connected slice forces total <= 6+1+39=46
  for(int i=0;i<64;i++){dist(U(1)<<i,s.m,s.d.data()+64*i);for(int j=0;j<64;j++){int d=s.d[64*i+j];if(d!=255){s.f[i]=max((int)s.f[i],d);s.b[j]=max((int)s.b[j],d);s.diam=max(s.diam,d);}}}
  maxd=max(maxd,s.diam);if(s.diam>=11){for(int x:s.b)s.bh[x]++;for(int x=38;x>=0;x--)s.bh[x]+=s.bh[x+1];V.push_back(move(s));}
 }
 long long totalWeak=0,compWeak=0;for(int a=0;a<4096;a++){if((a&uncond)||strongMask[a])continue;totalWeak++;for(int b=0;b<4096;b++){if((b&uncond)||strongMask[b])continue;if((a&b)==a||(a&b)==b)compWeak++;}}
cout<<"weak masks "<<totalWeak<<" comparable weak ordered pairs "<<compWeak<<" residual incomparable pairs "<<totalWeak*totalWeak-compWeak<<endl;
sort(V.begin(),V.end(),[](auto&a,auto&b){return a.diam>b.diam;});cout<<"slices "<<V.size()<<" strong "<<strong<<" connectivity tests "<<actually_tested<<" max nonstrong diameter "<<maxd<<" setup seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 long long pairs=0,ends=0,tested=0;int best=0;
 for(auto&s:V)for(auto&t:V){if(s.diam+t.diam<50)break;pairs++;for(int x:s.f)if(x+t.diam>=50)ends+=t.bh[50-x];}
 cout<<"eligible ordered pairs "<<pairs<<" endpoint pairs "<<ends<<" count seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 if(!run)return 0;
 for(auto&s:V)for(auto&t:V){if(s.diam+t.diam<50)break;for(int x=0;x<64;x++){if(s.f[x]+t.diam<50)continue;for(int y=0;y<64;y++){if(s.f[x]+t.b[y]<50)continue;tested++;int bor=0,band=63,gor=0,gand=63;bool havebad=false,havegood=false;int bestall=255;array<int,12> md;md.fill(255);
   for(int u=0;u<64;u++){int f=s.d[64*x+u],r=t.d[64*u+y];if(f==255||r==255)continue;int d=f+r+1;if(d<51){havebad=true;bor|=u;band&=u;if(bor==63&&band==0)break;}else{havegood=true;gor|=u;gand&=u;}}
   if(havegood&&( !havebad || ((~bor&gor&63)||(band&~gand&63)))){
    for(int u=0;u<64;u++){int f=s.d[64*x+u],r=t.d[64*u+y];if(f==255||r==255)continue;int d=f+r+1;bestall=min(bestall,d);for(int i=0;i<6;i++)md[2*i+(u>>i&1)]=min(md[2*i+(u>>i&1)],d);}
    int g=-1,val=bestall==255?0:bestall;for(int p=0;p<12;p++)if(md[p]!=255&&md[p]>val){val=md[p];g=p;}
    if(val>=51){cout<<"FOUND "<<val<<" masks "<<s.mask<<" "<<t.mask<<" start "<<x<<" goal "<<y<<" guard "<<g<<endl;ofstream o("answer-slice-portfolio.txt");o<<"vars 7\n";for(auto[p,e]:A)o<<"action "<<lit(p)<<" "<<lit(e)<<"\n";for(int e=0;e<12;e++){if(s.mask>>e&1)o<<"action -7 "<<lit(e)<<"\n";if(t.mask>>e&1)o<<"action +7 "<<lit(e)<<"\n";}o<<"action "<<(g<0?"-7":lit(g))<<" +7\nstart "<<bits(x,6)<<"0\ngoal "<<bits(y,6)<<"1\n";return 0;}
   }
   if(cap&&tested>=cap){cout<<"CAP unknown tested "<<tested<<endl;return 0;}
  }}}
 cout<<"EXACT no51 within fixed core one-pivot family; endpoint pairs "<<tested<<" / "<<ends<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
