// Independent direct combinatorial enumeration of marked cubic cores.
// No memoized cycle-hitting recursion. Check actual remaining edges for cuts.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;using L=uint64_t;vector<L> keys;U A[18],E[27],B[23],eAdj[27];int ei[18][18];vector<U>C4,C5;ofstream out;long long all0=0,all1=0,keep0=0,keep1=0;
bool valid(U one,U two){for(U c:C4)if(__builtin_popcount(c&one)+__builtin_popcount(c&two)<2)return false;for(U c:C5)if(!(c&one))return false;return true;}
void edge(int a,int b){B[a]|=1u<<b;B[b]|=1u<<a;}
bool bad(U S,int cap){int loss=0;for(U b=S;b;b&=b-1)loss+=__builtin_popcount(B[__builtin_ctz(b)]);int e=0;for(U b=S;b;b&=b-1)e+=__builtin_popcount(B[__builtin_ctz(b)]&S);loss-=e/2;return 32-loss>cap;}
bool cut(){U low=0,ALL=(1u<<23)-1;for(int i=0;i<23;i++)if(__builtin_popcount(B[i])<3)low|=1u<<i;U high=ALL^low;
for(U S=low;S;S=(S-1)&low){int k=__builtin_popcount(S);if(k==4&&bad(S,25))return true;
 if(k==3)for(U b=high;b;b&=b-1)if(bad(S|(b&-b),25))return true;
 if(k==5)for(U b=high;b;b&=b-1)if(bad(S|(b&-b),22))return true;
 if(k==4)for(U b=high;b;b&=b-1)for(U c=b&(b-1);c;c&=c-1)if(bad(S|(b&-b)|(c&-c),22))return true;
 }return false;}
void emit(U one,U two,int attachment){if(attachment<0)all0++;else all1++;keys.push_back(L(one)|(L(two)<<27)|(L(attachment+1)<<54));}
int main(int argc,char**argv){ifstream f(argv[1]);out.open(argv[2],ios::binary);string g;int n=0;auto st=chrono::steady_clock::now();while(f>>g){fill(A,A+18,0);memset(ei,-1,sizeof(ei));int p=0,k=0;for(int j=1;j<18;j++)for(int i=0;i<j;i++,p++)if((g[1+p/6]-63)>>(5-p%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;ei[i][j]=ei[j][i]=k;E[k++]=(1u<<i)|(1u<<j);}assert(k==27);
for(int i=0;i<27;i++){eAdj[i]=0;for(int j=0;j<27;j++)if(i!=j&&(E[i]&E[j]))eAdj[i]|=1u<<j;}C4.clear();C5.clear();
for(int size:{4,5})for(U mask=(1u<<size)-1;mask<(1u<<18);){bool ok=true;U em=0;for(U b=mask;b;b&=b-1){int i=__builtin_ctz(b);U h=A[i]&mask;if(__builtin_popcount(h)!=2){ok=false;break;}for(U c=h;c;c&=c-1)em|=1u<<ei[i][__builtin_ctz(c)];}if(ok)(size==4?C4:C5).push_back(em);
U x=mask&-mask,y=mask+x;mask=y|(((mask^y)>>2)/x);}
keys.clear();for(int a=0;a<27;a++)for(int b=a+1;b<27;b++)for(int c=b+1;c<27;c++)for(int d=c+1;d<27;d++)for(int e=d+1;e<27;e++){U M=(1u<<a)|(1u<<b)|(1u<<c)|(1u<<d)|(1u<<e);if(valid(M,0))emit(M,0,-1);}
for(int s=0;s<27;s++){U allowed=((1u<<27)-1)&~eAdj[s]&~(1u<<s);for(U b=allowed;b;b&=b-1)for(U c=b&(b-1);c;c&=c-1)for(U d=c&(c-1);d;d&=d-1){U M=(1u<<s)|(b&-b)|(c&-c)|(d&-d);if(valid(M,1u<<s))emit(M,1u<<s,-1);if(valid(M,0))emit(M,0,s);}}
sort(keys.begin(),keys.end());assert(adjacent_find(keys.begin(),keys.end())==keys.end());L count=keys.size();out.write((char*)&count,sizeof(count));out.write((char*)keys.data(),count*sizeof(L));n++;if(n%1000==0)cerr<<n<<" keep "<<keep0+keep1<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";}
cout<<"cores "<<n<<" noleaf "<<all0<<" leaf "<<all1<<" kept "<<keep0<<" "<<keep1<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";}
