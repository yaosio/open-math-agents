#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=array<U,8>;
void setb(M&m,int x){m[x>>6]|=1ULL<<(x&63);}bool get(const M&m,int x){return m[x>>6]>>(x&63)&1;}
M inter(M a,const M&b){for(int i=0;i<8;i++)a[i]&=b[i];return a;} M sub(M a,const M&b){for(int i=0;i<8;i++)a[i]&=~b[i];return a;}
int pc(M m){int r=0;for(U z:m)r+=__builtin_popcountll(z);return r;}bool empty(M m){for(U z:m)if(z)return false;return true;}
U perm(U x,int t){if(t&1)x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);if(t&2)x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);if(t&4)x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL);if(t&8)x=((x&0x00ff00ff00ff00ffULL)<<8)|((x>>8)&0x00ff00ff00ff00ffULL);if(t&16)x=((x&0x0000ffff0000ffffULL)<<16)|((x>>16)&0x0000ffff0000ffffULL);if(t&32)x=(x<<32)|(x>>32);return x;}
M shift(M d,int t){M r{};for(int i=0;i<8;i++)r[i^(t>>6)]=perm(d[i],t&63);return r;}
template<int N>void wht(int*a){for(int s=1;s<N;s*=2)for(int i=0;i<N;i+=2*s)for(int j=0;j<s;j++){int x=a[i+j],y=a[i+j+s];a[i+j]=x+y;a[i+j+s]=x-y;}}
vector<int> realize(const string&w){int cc[64];for(int i=0;i<64;i++)cc[i]=16-2*(unsigned char)w[i];wht<64>(cc);
 vector<int>cols;for(int i=0;i<64;i++){assert(cc[i]>=0&&cc[i]%64==0);for(int j=0;j<cc[i]/64;j++)cols.push_back(i);}assert(cols.size()==16);
 // Row reduction of relation rows; choose free columns as dual basis.
 unsigned r[6]={};for(int i=0;i<6;i++)for(int j=0;j<16;j++)if(cols[j]>>i&1)r[i]|=1u<<j;
 int pivot[6],k=0;for(int j=0;j<16;j++){int z=k;while(z<6&&!(r[z]>>j&1))z++;if(z==6)continue;swap(r[z],r[k]);for(int i=0;i<6;i++)if(i!=k&&(r[i]>>j&1))r[i]^=r[k];pivot[k++]=j;if(k==6)break;}assert(k==6);
 vector<unsigned>dual;for(int j=0;j<16;j++)if(find(pivot,pivot+6,j)==pivot+6){unsigned a=1u<<j;for(int i=0;i<6;i++)if(r[i]>>j&1)a|=1u<<pivot[i];dual.push_back(a);}assert(dual.size()==10);
 // all-ones is sum of all free-basis rows, so any 9 plus ones are a basis.
 vector<int>T(16);for(int j=0;j<16;j++)for(int i=0;i<9;i++)T[j]|=((dual[i]>>j)&1)<<i;
 for(int &x:T)x^=T.back();sort(T.begin(),T.end());assert(unique(T.begin(),T.end())==T.end());return T;}
int main(int argc,char**argv){string fname=argc>1?argv[1]:"a50-rank9-relcodes-16.bin";int cap=argc>2?atoi(argv[2]):1000000000;
 ifstream f(fname,ios::binary);string w(64,0);long long total=0,walshno=0,rootno=0,periodic=0,sumg=0;M ALL;ALL.fill(~0ULL);auto now=chrono::steady_clock::now();
 while(total<cap&&f.read(w.data(),64)){total++;vector<int>T=realize(w);M TM{},D{};for(int x:T){setb(TM,x);for(int y:T)setb(D,x^y);}
 for(int x:T)if(x&&shift(TM,x)==TM){periodic++;goto end;}
 {int t[512]={};for(int x:T)t[x]=1;wht<512>(t);int P[512]={},base=0;for(int u=1;u<512;u++){int z=abs(t[u]),m=18-z;if(z)m=min(m,32/z);int e=m/4*4,o=m>=2?((m-2)/4*4+2):0; // residue 0 possible when centroid char odd; residue 2 otherwise
 // if m<2, residue2 impossible. Rank9 T max14 => cap>=2.
 base+=e*e+o*o;P[u]=o*o-e*e;}
 wht<512>(P);int mx=*max_element(P,P+512);if(base+mx<2*(512*34-34*34)){walshno++;goto end;}}
 {M K=sub(ALL,D),G=K;for(int y=0;y<512&&!empty(G);y++)if(!get(TM,y)){
  M Q=G,sy{};int cnt=0;
  for(int t:T){int b=t^y;if(get(K,b)){setb(sy,b);cnt++;Q=inter(Q,shift(D,b));}}
  if(cnt==0){G={};break;} G=sub(G,sub(Q,sy));
 }if(empty(G)){rootno++;goto end;}sumg+=pc(G);}
 end:
 if(total%10000==0)cerr<<"total "<<total<<" periodic "<<periodic<<" walshno "<<walshno<<" rootno "<<rootno<<" surviving g total "<<sumg<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 }
 cerr<<"FINAL "<<total<<" periodic "<<periodic<<" walshno "<<walshno<<" rootno "<<rootno<<" surviving g total "<<sumg<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
}
