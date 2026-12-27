#include<bits/stdc++.h>
using namespace std;int p[16],sg[16][16],N[16][4],wid[16],id,sz=2,L=2;long long raw,nodes,pass;vector<array<int,7>> matchings;unordered_set<int>M;int enc(array<int,7> a){int x=0;for(int i=0;i<7;i++)x|=a[i]<<(3*i);return x;}
void makeMatch(){array<int,7>a{};function<void(int,int)> rec=[&](int used,int start){int code=enc(a);M.insert(code);for(int i=start;i<8;i++)if(!(used>>i&1))for(int j=i+1;j<8;j++)if(!(used>>j&1)){a[(i^j)-1]++;rec(used|(1<<i)|(1<<j),i+1);a[(i^j)-1]--;}};rec(0,0);for(int z:M){array<int,7>a;for(int i=0;i<7;i++)a[i]=z>>(3*i)&7;matchings.push_back(a);}}
bool matchpack(array<int,7> c,int L){for(int x:c)if(x>4*L)return false;if(L==1)return M.count(enc(c));for(auto&a:matchings){array<int,7>b;bool good=true;for(int i=0;i<7;i++){b[i]=c[i]-a[i];if(b[i]<0||b[i]>4){good=false;break;}}if(good&&M.count(enc(b)))return true;}return false;}
int conv(int y,int z,int h){int v=0;for(int i=0;i<sz;i++)v+=N[y][i]*N[z][i^h];return v;}
int comp(int y,int z){int j=__builtin_ctz(z);return (y&((1<<j)-1))|((y>>(j+1))<<j);}
bool check(){
 for(int h=0;h<sz;h++){
  int t=0;for(int y=0;y<16;y++){int z=conv(y,y,h);if(h==0)z-=y?p[y]:2*p[y];t+=(y?2:1)*z;}
  int q0=t/2;if(!h)for(int y=1;y<16;y++)q0+=p[y]>0;if(q0<16*L-(h==0))return false;
  for(int z=1;z<16;z++){
   int e=conv(0,z,h),total=0;array<int,7>c{};for(int a=1;a<16;a++){int b=a^z;if(a>=b)continue;int i=a;if(a>>__builtin_ctz(z)&1)i=b;int k=comp(i,z);assert(k>=1&&k<=7);int r=conv(a,b,h);c[k-1]=r;total+=r;}
   if(e+2*total<8*L)return false;
   if(e+2*total==8*L&&!matchpack(c,L))return false;
  }
 }
 return true;
}
int main(int argc,char**argv){makeMatch();for(int i=0;i<16;i++)for(int j=0;j<16;j++)sg[i][j]=1-2*(__builtin_popcount(i&j)&1);
 string tag;while(cin>>tag>>id){for(int &x:p)cin>>x;nodes=raw=pass=0;
  vector<int>Y;for(int y=0;y<16;y++)if(p[y])Y.push_back(y);
  // Each signed half imbalance divided by 2 is z_y in [-p_y,p_y].
  // y=0 every integer; y!=0 step2. Affine shear lets the first nonzero
  // independent cell imbalances be nonnegative.
  int d=Y.size(),lo[17][16]={},hi[17][16]={},v[16]={};
  for(int i=d-1;i>=0;i--){int y=Y[i];for(int q=0;q<16;q++)lo[i][q]=lo[i+1][q]-p[y],hi[i][q]=hi[i+1][q]+p[y];}
  function<void(int,unsigned)> rec=[&](int i,unsigned span){nodes++;if(i==d){raw++;if(check()){pass++;cout<<"PROFILE "<<id;for(int y=0;y<16;y++)for(int x=0;x<2;x++)cout<<" "<<N[y][x];cout<<'\n';}return;}
   int y=Y[i],a=16|y;bool independent=!(span>>a&1); // 32-bit span, affine vectors
   for(int z=-p[y];z<=p[y];z+=y?2:1){if(independent&&z<0)continue;bool ok=true;for(int q=0;q<16;q++){v[q]+=z*sg[q][y];if(v[q]+lo[i+1][q]>8||v[q]+hi[i+1][q]<-8)ok=false;}
    if(ok){N[y][0]=y?(p[y]+z)/2:p[y]+z;N[y][1]=y?p[y]-N[y][0]:2*p[y]-N[y][0];unsigned sp=span;if(independent&&z)for(int x=0;x<32;x++)if(span>>x&1)sp|=1u<<(x^a);rec(i+1,sp);}
    for(int q=0;q<16;q++)v[q]-=z*sg[q][y];
   }
  };
  // clear layers of zero mass before each profile
  memset(N,0,sizeof N);rec(0,1);
  cerr<<"id "<<id<<" nodes "<<nodes<<" Walsh "<<raw<<" pass "<<pass<<endl;
 }
}
