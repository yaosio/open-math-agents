#include <bits/stdc++.h>
using namespace std;int R,P[20]={0,1,2,4,8,16},C[32],base[26],minr;long long all=0,pass=0,good=0,choices=0;map<vector<int>,long long>hist;
void dfs(int k,int start){if(k==R){
 ++all;for(int g=1;g<32;g++)if(C[g]<minr)return;++pass;
 // For q16: two high4 fibers, others3. Every multiplicity3 difference
 // must use both high vertices. For q17: all3 except one2, min4 suffices.
 // For q18: four low2 fibers, others3; multiplicity4 difference can touch
 // at most one low endpoint. (For C>=5, at most4 lows possible; weighted final test.)
 vector<int>E;
 if(R==16){for(int i=0;i<R;i++){bool ok=true;for(int g=1;g<32;g++)if(C[g]==3){bool hit=false;for(int j=0;j<R;j++)if((P[i]^P[j])==g)hit=true;if(!hit){ok=false;break;}}if(ok)E.push_back(P[i]);}if(E.size()<2)return;choices+=E.size()*(E.size()-1)/2;}
 if(R==18){using U=uint32_t;vector<U> M;for(int g=1;g<32;g++)if(C[g]<=5){U m=0;for(int i=0;i<R;i++)for(int j=0;j<i;j++)if((P[i]^P[j])==g)m|=1u<<i|1u<<j;M.push_back(m);}
  int sols=0;for(int a=0;a<R;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++)for(int d=0;d<c;d++){
   U m=1u<<a|1u<<b|1u<<c|1u<<d;bool ok=true;
   for(int g=1;g<32&&ok;g++)if(C[g]<=5){int val=0;for(int i=0;i<R;i++)for(int j=0;j<i;j++)if((P[i]^P[j])==g)val+=(3-int(m>>i&1))*(3-int(m>>j&1));if(val<32)ok=false;}
   if(ok)sols++;
  }
  if(!sols)return;choices+=sols;
 }
 ++good;vector<int>h(12);for(int g=1;g<32;g++)++h[C[g]];hist[h]++;
 if(good<=5){cout<<"support ";for(int i=0;i<R;i++)cout<<P[i]<<",";cout<<" eligible ";for(int x:E)cout<<x<<",";cout<<" hist ";for(int x:h)cout<<x<<",";cout<<endl;}
 return;
 }
 for(int i=start;i<=26-(R-k);i++){int x=base[i];P[k]=x;for(int j=0;j<k;j++)C[x^P[j]]++;dfs(k+1,i+1);for(int j=0;j<k;j++)C[x^P[j]]--;}
}
int main(int argc,char**argv){R=atoi(argv[1]);minr=R==16?3:4;int b=0;for(int x=1;x<32;x++)if(x&(x-1))base[b++]=x;assert(b==26);for(int i=0;i<6;i++)for(int j=0;j<i;j++)C[P[i]^P[j]]++;auto t=chrono::steady_clock::now();dfs(6,0);cout<<"all "<<all<<" pass "<<pass<<" good "<<good<<" choices "<<choices<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;for(auto&[h,n]:hist){for(int z:h)cout<<z<<",";cout<<" count "<<n<<endl;}}
