#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){unordered_set<U> expected;string tag;while(cin>>tag){int i,p[16];cin>>i;for(int&x:p)cin>>x;U z=0;for(int x=0;x<16;x++)z|=U(p[x^i])<<(4*x);expected.insert(z);}
 ifstream f("a50-rank4-population-reps.txt");int id,n=0;long long total=0;
 while(f>>tag>>id){int p[16];for(int&x:p)f>>x;unordered_set<U>orbit;
  int map[16];for(int a=1;a<16;a++)for(int b=1;b<16;b++)if(a!=b)for(int c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b)){int vec[]={0,a,b,a^b,c,a^c,b^c,a^b^c};for(int d=1;d<16;d++)if(find(vec,vec+8,d)==vec+8){for(int i=0;i<16;i++)map[i]=vec[i&7]^(i&8?d:0);U z=0;for(int i=0;i<16;i++)z|=U(p[i])<<(4*map[i]);orbit.insert(z);}}
  for(U z:orbit)assert(expected.erase(z)==1);total+=orbit.size();n++;
 }
 assert(expected.empty());cout<<"PASS "<<n<<" representatives, "<<total<<" labeled profiles partitioned by explicit GL4 maps"<<endl;
}
