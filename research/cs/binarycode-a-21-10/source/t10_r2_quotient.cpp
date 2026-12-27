// Exact GF(2) rank/Arf and small-kernel-relation filters for saturated t10 r2 p25 q19.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;constexpr U ALL=(1u<<19)-1, FIRST=(1u<<18)-1;
U A[19],K[18],deg; int parity(U x){return __builtin_parity(x);}
int bil(U x,U y){int z=0;for(;x;x&=x-1)z^=parity(K[__builtin_ctz(x)]&y);return z;}
int q(U x){int z=parity(x&deg);for(;x;x&=x-1){int i=__builtin_ctz(x);z^=parity(K[i]&(x^(1u<<i)));}return z;}
pair<int,int> decomp(vector<U>&rad){vector<U> b;for(int i=0;i<18;i++)b.push_back(1u<<i);int r=0,af=0;while(1){int i=-1,j=-1;for(int u=0;u<(int)b.size()&&i<0;u++)for(int v=u+1;v<(int)b.size();v++)if(bil(b[u],b[v])){i=u;j=v;break;}if(i<0){rad=b;return {r,af};}U x=b[i],y=b[j];af^=q(x)&q(y);vector<U> nb;for(int u=0;u<(int)b.size();u++)if(u!=i&&u!=j){U z=b[u];if(bil(z,y))z^=x;if(bil(z,x))z^=y;nb.push_back(z);}b.swap(nb);r+=2;}}
bool impossible(U a){if(parity(a))a^=ALL;int k=__builtin_popcount(a),d=parity(a&deg),w=4*d,edges=0;for(U b=a;b;b&=b-1)edges+=__builtin_popcount(A[__builtin_ctz(b)]&a);edges/=2;if(k==2)return true;int ub=21*k*k/4-((k/2)%2?21-w:w);int lb=5*k*(k-1)+6*edges;if(lb>ub)return true;if(!d && edges%2 && edges<=3 && k>0)return true;return false;}
map<pair<int,int>,vector<vector<int>>> memo;
void subspaces(int s,int h,int piv,vector<int>&p,vector<vector<int>>&out){if((int)p.size()==h){vector<pair<int,int>> pos;for(int i=0;i<h;i++)for(int j=p[i]+1;j<s;j++)if(find(p.begin(),p.end(),j)==p.end())pos.push_back({i,j});for(int mask=0;mask<(1<<pos.size());mask++){vector<int>b;for(int j:p)b.push_back(1<<j);for(int k=0;k<(int)pos.size();k++)if(mask>>k&1)b[pos[k].first]|=1<<pos[k].second;out.push_back(b);}return;}for(int j=piv;j<=s-(h-p.size());j++){p.push_back(j);subspaces(s,h,j+1,p,out);p.pop_back();}}
const vector<vector<int>>& spaces(int s,int h){auto key=make_pair(s,h);auto it=memo.find(key);if(it!=memo.end())return it->second;vector<int>p;auto &out=memo[key];subspaces(s,h,0,p,out);return out;}
bool inspan(int a,const vector<int>&b){for(int x:b)if(a>>__builtin_ctz(x)&1)a^=x;return a==0;}
int main(int argc,char**argv){ifstream f(argv[1]);ofstream o(argv[2]),low(argv[3]);string l;long long idx=0,valid=0,closed=0,quotient=0;map<tuple<int,int,int>,long long> counts;map<int,long long> survive,removed;auto start=chrono::steady_clock::now();while(f>>l){assert(l[0]-63==19);fill(A,A+19,0);int h=0;for(int j=1;j<19;j++)for(int i=0;i<j;i++,h++)if((l[1+h/6]-63)>>(5-h%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}deg=0;for(int i=0;i<19;i++)if(parity(A[i]))deg|=1u<<i;for(int i=0;i<18;i++){K[i]=0;for(int j=0;j<18;j++)if(i!=j&&(1^((deg>>i)&1)^((deg>>j)&1)^((A[i]>>j)&1)))K[i]|=1u<<j;}
vector<U> rad;auto[r,af]=decomp(rad);int s=rad.size(),t=(16-r)/2,qr=0;for(int j=0;j<s;j++)if(q(rad[j]))qr|=1<<j;counts[{r,af,qr!=0}]++;if(r>16 || (r==16&&(af||qr))){closed++;idx++;continue;}assert(s<=8);valid++;vector<int> forbid;for(int x=1;x<(1<<s);x++){U a=0;for(int i=0;i<s;i++)if(x>>i&1)a^=rad[i];if(impossible(a))forbid.push_back(x);}
// Any 1 or 3 d16 edges' boundary gives XOR of odd many weight16 differences.
 // Their agreement 5-sets cannot cover enough coordinates to give weight0 or4.
 // Also a 3-star has disjoint agreement sets, so its XOR with one further edge
 // has weight>=10 and cannot yield a projected null relation.
 vector<U> edge;for(int i=0;i<19;i++)for(int j=i+1;j<19;j++)if(A[i]>>j&1)edge.push_back((1u<<i)|(1u<<j));
 unordered_set<U> bad(edge.begin(),edge.end());
 for(int i=0;i<(int)edge.size();i++)for(int j=i+1;j<(int)edge.size();j++)for(int k=j+1;k<(int)edge.size();k++)bad.insert(edge[i]^edge[j]^edge[k]);
 for(int i=0;i<19;i++)if(__builtin_popcount(A[i])==3){U star=A[i]^(1u<<i);for(U e:edge)if(!(e>>i&1))bad.insert(star^e);}
 // Five edges covered by two vertices: at most two can agree in a column.
 // If projected boundary is null with d(S)=0, odd total agreements at
 // every coordinate would mean exactly 21 occurrences, not 25.
 for(int u=0;u<19;u++)for(int v=u+1;v<19;v++){vector<U> E;for(U e:edge)if(e&((1u<<u)|(1u<<v)))E.push_back(e);if(E.size()<5)continue;U z=0;for(U e:E)z^=e;if(E.size()==5){if(!parity(z&deg))bad.insert(z);}else for(U e:E){U a=z^e;if(!parity(a&deg))bad.insert(a);}}
 // Three-edge path plus disjoint edge. If d(S)=0, all columns have
 // even number of agreeing edges; middle edge must agree iff the
 // fourth does, and first iff third. Equal first/third differences
 // force closing d16 edge, contradicting girth.
 for(int b=0;b<19;b++)for(U bb=A[b];bb;bb&=bb-1){int c=__builtin_ctz(bb);if(c<b)continue;for(U aa=A[b]&~(1u<<c);aa;aa&=aa-1){int a=__builtin_ctz(aa);for(U dd=A[c]&~(1u<<b);dd;dd&=dd-1){int d=__builtin_ctz(dd);U mask=(1u<<a)|(1u<<b)|(1u<<c)|(1u<<d);for(U e:edge)if(!(e&mask)){U z=e^(1u<<a)^(1u<<d);if(!parity(z&deg))bad.insert(z);}}}}
 for(int x=1;x<(1<<s);x++){U a=0;for(int i=0;i<s;i++)if(x>>i&1)a^=rad[i];if(parity(a))a^=ALL;if(bad.count(a))forbid.push_back(x);}
 sort(forbid.begin(),forbid.end());forbid.erase(unique(forbid.begin(),forbid.end()),forbid.end());
 long long ok=0;for(int dim=0;dim<=t;dim++){if(dim==t&&af&&!qr)continue;for(auto& H:spaces(s,dim)){if(!inspan(qr,H))continue;bool good=true;for(int x:forbid){bool alive=false;for(int y:H)if(parity(x&y)){alive=true;break;}if(!alive){good=false;break;}}if(good){ok++;}}}
if(ok){survive[r]++;quotient+=ok;o<<l<<'\n';if(r<16)low<<l<<" "<<ok<<" "<<idx<<"\n";}else removed[r]++;idx++;}
cout<<"graphs "<<idx<<" rank-survive "<<valid<<" rank-closed "<<closed<<" quotient-survive "<<quotient<<"\n";for(auto [k,c]:counts){auto [r,a,z]=k;cout<<"rank "<<r<<" arf "<<a<<" qrad "<<z<<" count "<<c<<"\n";}for(auto [r,c]:survive)cout<<"rank "<<r<<" survive "<<c<<" newly-closed "<<removed[r]<<"\n";cout<<"seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";}
