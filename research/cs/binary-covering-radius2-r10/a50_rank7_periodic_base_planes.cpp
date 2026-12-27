#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
U xorsum(U A,U B){U C=0;for(U a=A;a;a&=a-1)for(U b=B;b;b&=b-1)C|=1ULL<<(__builtin_ctzll(a)^__builtin_ctzll(b));return C;}
int main(int argc,char**argv){int w=atoi(argv[1]);ifstream f(argv[2]);int A[8]={0,1,2,4,8,16,32,(1<<w)-1};U D=1;for(int a:A)for(int b:A)D|=1ULL<<(a^b);vector<U>P;string line;
 while(getline(f,line)){stringstream ss(line);string tag,m;int n;ss>>tag>>n>>m;if(n!=8)continue;replace(m.begin(),m.end(),',',' ');stringstream t(m);int x;U p=0;while(t>>x)p|=1ULL<<x;assert(__builtin_popcountll(p)==8);P.push_back(p);}
 int n=P.size();vector<vector<U>>coset(n);for(int i=0;i<n;i++){U seen=0;for(int x=0;x<64;x++)if(!(seen>>x&1)){U C=xorsum(1ULL<<x,P[i]);coset[i].push_back(C);seen|=C;}}
 U sum[32][32];for(int i=0;i<n;i++)for(int j=0;j<n;j++)sum[i][j]=xorsum(P[i],P[j]);
 int combos=0,outer=0,inner=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){
 combos++;int Q[4]={a,b,c,d};bool ok=true;for(int i=1;i<4;i++){int j=(i==1?2:1),k=6-i-j;U X=sum[a][Q[i]],Y=sum[Q[j]][Q[k]];if(X==~0ULL&&Y==~0ULL)continue;if(__builtin_popcountll(X)!=32||X!=Y){ok=false;break;}}
 if(!ok)continue;outer++;
 U M=~(D|P[a]|P[b]|P[c]|P[d]);
 bool good=false;for(int i:Q)for(int j:Q)if(i<=j)for(U X:coset[i])for(U Y:coset[j]){U rem=M&~(X|Y);if(!rem){good=true;break;}if(i==j&&__builtin_popcountll(rem)==1&&(xorsum(X,Y)&rem)){good=true;break;}}
 if(good){inner++;cout<<"KEEP "<<a<<" "<<b<<" "<<c<<" "<<d<<" missing "<<__builtin_popcountll(M)<<endl;}
 }
 cerr<<"w "<<w<<" tilers "<<n<<" combos "<<combos<<" outer "<<outer<<" inner "<<inner<<endl;
}
