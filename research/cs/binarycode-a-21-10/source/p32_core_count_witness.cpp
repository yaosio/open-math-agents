// Core enumeration for m23 p32: no leaf = cubic18 + five deg2
// (at most one double subdivision); leaf = cubic18 + attachment
// subdivision + three distinct deg2 + leaf. Short cycles must be lengthened.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;using L=uint64_t;U A[18],B[23],E[27],eAdj[27];int ei[18][18],x[27],sp;vector<pair<U,int>> cyc;unordered_set<L> seen;long long count0=0,count1=0,states=0,kept0=0,kept1=0;ofstream out,keys;vector<L> assignments;U wit=0;
void path(int root,int v,int len,int goal,U mask,U em){if(len==goal){if(A[v]>>root&1)cyc.push_back({em|(1u<<ei[v][root]),6-goal});return;}for(U b=A[v]&~mask&~((1u<<(root+1))-1);b;b&=b-1){int i=__builtin_ctz(b);path(root,i,len+1,goal,mask|(1u<<i),em|(1u<<ei[v][i]));}}
void edge(int a,int b){B[a]|=1u<<b;B[b]|=1u<<a;}
void printg(){out<<char(63+23);int z=0,k=0;for(int j=1;j<23;j++)for(int i=0;i<j;i++){z=(z<<1)|(B[i]>>j&1);if(++k==6){out<<char(63+z);z=k=0;}}if(k)out<<char(63+(z<<(6-k)));out<<'\n';}
bool badsmall(){U low=0;int d[23];for(int i=0;i<23;i++){d[i]=3-__builtin_popcount(B[i]);if(d[i])low|=1u<<i;}
 // k4 deletion exact for low-rich subsets: need deficit+internal edges>=6.
 for(U s=low;s;s=(s-1)&low){int k=__builtin_popcount(s),D=0,e=0;for(U b=s;b;b&=b-1){int i=__builtin_ctz(b);D+=d[i];e+=__builtin_popcount(B[i]&s);}e/=2;if(k==4&&D+e>=6){wit=s;return true;}if(k==3&&D>=3)for(U b=((1u<<23)-1)^low;b;b&=b-1)if(D+e+__builtin_popcount(B[__builtin_ctz(b)]&s)>=6){wit=s|(b&-b);return true;}
 // k6,5 low+1 high, or 4 low+2 high
 if(k==5&&D>=4)for(U b=((1u<<23)-1)^low;b;b&=b-1)if(D+e+__builtin_popcount(B[__builtin_ctz(b)]&s)>=9){wit=s|(b&-b);return true;}
 if(k==4&&D>=4){U h=((1u<<23)-1)^low;for(U b=h;b;b&=b-1){int i=__builtin_ctz(b),v=D+e+__builtin_popcount(B[i]&s);if(v+4<9)continue;for(U a=b&(b-1);a;a&=a-1){int j=__builtin_ctz(a);if(v+__builtin_popcount(B[j]&s)+bool(B[i]>>j&1)>=9){wit=s|(1u<<i)|(1u<<j);return true;}}}}
 }
 return false;}
void finish(){U one=0,two=0;for(int i=0;i<27;i++){if(x[i])one|=1u<<i;if(x[i]==2)two|=1u<<i;}assignments.push_back(L(one)|(L(two)<<27)|(L(sp+1)<<54));if(sp<0)count0++;else count1++;fill(B,B+23,0);int v=18,leafParent=-1;
for(int i=0;i<27;i++){int a=__builtin_ctz(E[i]),b=__builtin_ctz(E[i]&(E[i]-1)),last=a;for(int j=0;j<x[i];j++){edge(last,v);if(i==sp)leafParent=v;last=v++;}edge(last,b);}
if(sp>=0){assert(v==22&&leafParent>=0);edge(leafParent,v++);}assert(v==23);
wit=0;if(badsmall()){assert(wit);int rem=0,cap=__builtin_popcount(wit)==4?25:22;assert(__builtin_popcount(wit)==4||__builtin_popcount(wit)==6);for(int i=0;i<23;i++)if(!(wit>>i&1))for(int j=i+1;j<23;j++)if(!(wit>>j&1)&&(B[i]>>j&1))rem++;assert(rem>cap);return;}if(sp<0)kept0++;else kept1++;printg();}
bool allowed(int i,bool dbl,U marked){if(sp>=0)return i!=sp&&!(eAdj[sp]>>i&1)&&x[i]==0;if(x[i]>=2)return false;if(x[i]==1){if(dbl)return false;if(eAdj[i]&marked)return false;}else if(dbl){for(int j=0;j<27;j++)if(x[j]==2&&(eAdj[j]>>i&1))return false;}return true;}
void dfs(int used,int goal,U marked,U doublem){L key=L(marked)|(L(doublem)<<27);if(!seen.insert(key).second)return;states++;bool dbl=doublem;U choice=0;int best=100;for(auto [c,req]:cyc){int have=__builtin_popcount(c&marked)+__builtin_popcount(c&doublem);if(have>=req)continue;if(used==goal)return;U poss=0;for(U b=c;b;b&=b-1){int i=__builtin_ctz(b);if(allowed(i,dbl,marked))poss|=1u<<i;}if(!poss)return;int bound=__builtin_popcount(poss);if(bound<best){best=bound;choice=poss;}}
if(used==goal){finish();return;}if(!choice){for(int i=0;i<27;i++)if(allowed(i,dbl,marked))choice|=1u<<i;}
for(U b=choice;b;b&=b-1){int i=__builtin_ctz(b);U bit=1u<<i;int old=x[i]++;dfs(used+1,goal,marked|bit,doublem|(old?bit:0));x[i]--;}
}
int main(int argc,char**argv){ifstream f(argv[1]);out.open(argv[2]);keys.open(argv[3],ios::binary);string g;long long n=0;auto start=chrono::steady_clock::now();while(f>>g){fill(A,A+18,0);int k=0,e=0;for(int j=1;j<18;j++)for(int i=0;i<j;i++,k++)if((g[1+k/6]-63)>>(5-k%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;ei[i][j]=ei[j][i]=e;E[e++]=(1u<<i)|(1u<<j);}assert(e==27);for(int i=0;i<27;i++){eAdj[i]=0;for(int j=0;j<27;j++)if(i!=j&&(E[i]&E[j]))eAdj[i]|=1u<<j;}cyc.clear();for(int i=0;i<18;i++)for(int l:{4,5})path(i,i,1,l,1u<<i,0);sort(cyc.begin(),cyc.end());cyc.erase(unique(cyc.begin(),cyc.end()),cyc.end());
assignments.clear();sp=-1;fill(x,x+27,0);seen.clear();dfs(0,5,0,0);
for(sp=0;sp<27;sp++){fill(x,x+27,0);x[sp]=1;seen.clear();dfs(1,4,1u<<sp,0);}
sort(assignments.begin(),assignments.end());assert(adjacent_find(assignments.begin(),assignments.end())==assignments.end());L count=assignments.size();keys.write((char*)&count,sizeof(count));keys.write((char*)assignments.data(),count*sizeof(L));n++;if(n%1000==0)cerr<<n<<" noleaf "<<count0<<" leaf "<<count1<<" kept "<<kept0+kept1<<" states "<<states<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";}
cout<<"cores "<<n<<" noleaf "<<count0<<" leaf "<<count1<<" kept noleaf "<<kept0<<" leaf "<<kept1<<" states "<<states<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";}
