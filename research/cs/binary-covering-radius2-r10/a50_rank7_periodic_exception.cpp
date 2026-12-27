#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
U xsum(U A,U B){U C=0;for(U a=A;a;a&=a-1)for(U b=B;b;b&=b-1)C|=1ULL<<(__builtin_ctzll(a)^__builtin_ctzll(b));return C;}
vector<U>read(string name,int size){ifstream f(name);vector<U>R;string line;while(getline(f,line)){stringstream ss(line);string tag,m;int n;ss>>tag>>n>>m;if(n!=size)continue;replace(m.begin(),m.end(),',',' ');stringstream t(m);int x;U p=0;while(t>>x)p|=1ULL<<x;assert(__builtin_popcountll(p)==size);R.push_back(p);}return R;}
int main(int argc,char**argv){int w=atoi(argv[1]),A[8]={0,1,2,4,8,16,32,(1<<w)-1};U D=1;for(int a:A)for(int b:A)D|=1ULL<<(a^b);auto P=read(argv[2],8);auto E=read(argv[3],10);int n=P.size();U sum[32][32];for(int i=0;i<n;i++)for(int j=0;j<n;j++)sum[i][j]=xsum(P[i],P[j]);
 long long tested=0,inner=0,outer=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
 int Q[3]={a,b,c};if(__builtin_popcountll(sum[a][b])<32||__builtin_popcountll(sum[a][c])<32||__builtin_popcountll(sum[b][c])<32)continue;
 for(U C:E){tested++;if((D|P[a]|P[b]|P[c]|xsum(C,C))!=~0ULL)continue;inner++;bool ok=true;
 for(int i=0;i<3;i++){int j=(i==0?1:0),k=3-i-j;U H=sum[Q[j]][Q[k]],W=P[Q[i]];int counts[64]={};
  for(U x=C;x;x&=x-1)for(U y=W;y;y&=y-1)counts[__builtin_ctzll(x)^__builtin_ctzll(y)]++;
  if(H==~0ULL){for(int v:counts)if(v<1)ok=false;}
  else{bool h=true,z=true;for(int x=0;x<64;x++)if(counts[x]<2){if(H>>x&1)h=false;else z=false;}if(!(h||z))ok=false;}
  if(!ok)break;
 }
 if(ok){outer++;cout<<"KEEP "<<a<<" "<<b<<" "<<c<<" C ";for(U c=C;c;c&=c-1)cout<<__builtin_ctzll(c)<<",";cout<<endl;}
 }
 }
 cerr<<"w "<<w<<" tested "<<tested<<" internal "<<inner<<" outer "<<outer<<endl;
}
