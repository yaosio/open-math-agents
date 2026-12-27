#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int f[16],col[16],assign[16],deg[16],dx1,dy2,dx2;
struct Cell{int d,v;array<int,4>p;};
vector<Cell>cells;
int mul(int a,int b){int z=0;while(b){if(b&1)z^=a;b>>=1;a<<=1;if(a&4)a^=7;}return z;}
bool good(const Cell&c){int a=col[c.p[0]],b=col[c.p[1]],x=col[c.p[2]],y=col[c.p[3]];
 if(a>=0&&b>=0&&a==b)return false;if(x>=0&&y>=0&&x==y)return false;
 return (a<0||x<0||a==x)&&(b<0||y<0||b==y) || (a<0||y<0||a==y)&&(b<0||x<0||b==x);}
bool touched(const Cell&c){
 int d=c.d,v=c.v;
 return v==(f[0]^dx1^f[d]) || v==(f[dy2]^dx2^f[dy2^d]);
}
vector<int>active;vector<int>incident[16];long long nodes,colors,linear_ok;U row[32];
bool add(U r){U z=r&0xffffffffULL;while(z){int p=63-__builtin_clzll(z);if(row[p])r^=row[p],z=r&0xffffffffULL;else{row[p]=r;return true;}}return !(r>>32);}
long long globalnodes=0;int maxfree=0;
bool checkcolors(){
 colors++;fill(row,row+32,0);
 for(int id:active){auto c=cells[id];int h=col[c.p[0]]^col[c.p[1]];assert(h);int l=1;while(__builtin_parity(l&h))l++;assert(l<4);
 U r=1ULL<<32;for(int p:c.p)for(int b=0;b<2;b++)if(l>>b&1)r^=1ULL<<(2*p+b);if(!add(r))return false;}
 linear_ok++;
 // Gauge k_y += affine map of y (all pair sums for each d shift identically).
 // extra k values can shift accordingly, no loss. Fix k at 0 and e_i.
 for(int p:{0,1,2,4,8})for(int b=0;b<2;b++)assert(add(1ULL<<(2*p+b)));
 vector<int>free;for(int i=0;i<32;i++)if(!row[i])free.push_back(i);
 maxfree=max(maxfree,(int)free.size());if(free.size()>20){cerr<<"free cap "<<free.size()<<endl;return false;}
 for(U t=0;t<(1ULL<<free.size());t++){U k=0;for(int j=0;j<(int)free.size();j++)if(t>>j&1)k|=1ULL<<free[j];for(int i=0;i<32;i++)if(row[i]&&(__builtin_parityll(row[i]&k)!=(row[i]>>32&1)))k^=1ULL<<i;
 vector<int>A;for(int j=0;j<4;j++)for(int h=0;h<4;h++)A.push_back(8*j+h+(j==3?4:0)); // T, side bit9=0, external y=0
 for(int y=0;y<16;y++){int p=(1<<9)|(y<<5)|(f[y]<<3)|(k>>(2*y)&3);A.push_back(p);A.push_back(p^4^col[y]);}
 bool used[1024]={};for(int p:A)used[p]=true;
 for(int h=0;h<8;h++){int p=(1<<9)|((f[0]^dx1)<<3)|h;if(used[p])continue;
 for(int j=0;j<8;j++){int b=(1<<9)|(dy2<<5)|((f[dy2]^dx2)<<3)|j;if(p==b||used[b])continue;bitset<1024>C;C[0]=1;for(int i=0;i<48;i++)for(int l=0;l<i;l++)C[A[i]^A[l]]=1;for(int a:A){C[p^a]=1;C[b^a]=1;}C[p^b]=1;
 if(C.count()==1024){cout<<"WITNESS ";for(int a:A)cout<<a<<" ";cout<<p<<" "<<b<<endl;return true;}
 }}
 }
 return false;
}
bool dfs(int depth,int usedColors){
 nodes++;if(depth==16)return checkcolors();
 int a=assign[depth];for(int c=0;c<min(4,usedColors+1);c++){
 col[a]=c;bool ok=true;for(int id:incident[a])if(!good(cells[id])){ok=false;break;}
 if(ok&&dfs(depth+1,max(usedColors,c+1)))return true;col[a]=-1;}
 return false;
}
int main(){for(int y=0;y<16;y++)f[y]=mul(y&3,y>>2);for(int d=1;d<16;d++){vector<int>L[4];for(int a=0;a<16;a++)if(a<(a^d))L[f[a]^f[a^d]].push_back(a);for(int v=0;v<4;v++){assert(L[v].size()==2);cells.push_back({d,v,{L[v][0],L[v][0]^d,L[v][1],L[v][1]^d}});}}
 for(dx1=0;dx1<4;dx1++)for(dy2=0;dy2<16;dy2++)for(dx2=0;dx2<4;dx2++){
  nodes=colors=linear_ok=0;active.clear();fill(deg,deg+16,0);for(auto&v:incident)v.clear();for(int i=0;i<(int)cells.size();i++)if(!touched(cells[i])){active.push_back(i);for(int p:cells[i].p){incident[p].push_back(i);deg[p]++;}}
  // Constraint ordering greedily maximize already-assigned neighbors.
  bool done[16]={};for(int j=0;j<16;j++){int best=-1,sc=-1;for(int p=0;p<16;p++)if(!done[p]){int s=deg[p];for(int id:incident[p]){int n=0;for(int a:cells[id].p)n+=done[a];s+=n*n*20;}if(s>sc){sc=s;best=p;}}assign[j]=best;done[best]=true;}
  fill(col,col+16,-1);if(dfs(0,0))return 0;globalnodes+=nodes;
  cerr<<"extra "<<dx1<<","<<dy2<<","<<dx2<<" cells "<<active.size()<<" nodes "<<nodes<<" colors "<<colors<<" linear "<<linear_ok<<endl;
 }
 cerr<<"total nodes "<<globalnodes<<" maxfree "<<maxfree<<endl;
}
