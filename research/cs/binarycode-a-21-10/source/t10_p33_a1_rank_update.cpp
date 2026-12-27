// Exact single distance12 perturbation test using quadratic Gauss sums.
// Q_F=Q0+ell_u ell_v, ell_u(x)=x_u+sum_i x_i (x_22=0).
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;constexpr U FULL=(1u<<22)-1,ALL=(1u<<23)-1;U A[23],K[22],deg;int parity(U x){return __builtin_parity(x);}
int bil(U*K,U x,U y){int z=0;for(;x;x&=x-1)z^=parity(K[__builtin_ctz(x)]&y);return z;}
int quad(U*K,U qm,U x){int z=parity(x&qm);for(;x;x&=x-1){int i=__builtin_ctz(x);z^=parity(K[i]&(x^(1u<<i)));}return z;}
struct Dec{int r=0,af=0,qr=0;vector<U> sym,rad;};
Dec decomp(U*K,U qm){Dec D;vector<U>b;for(int i=0;i<22;i++)b.push_back(1u<<i);for(;;){int i=-1,j=-1;for(int u=0;u<(int)b.size()&&i<0;u++)for(int v=u+1;v<(int)b.size();v++)if(bil(K,b[u],b[v])){i=u;j=v;break;}if(i<0){D.rad=b;for(int i=0;i<(int)b.size();i++)if(quad(K,qm,b[i]))D.qr|=1<<i;return D;}U x=b[i],y=b[j];D.sym.push_back(x);D.sym.push_back(y);D.af^=quad(K,qm,x)&quad(K,qm,y);vector<U>nb;for(int u=0;u<(int)b.size();u++)if(u!=i&&u!=j){U z=b[u];if(bil(K,z,y))z^=x;if(bil(K,z,x))z^=y;nb.push_back(z);}b.swap(nb);D.r+=2;}}
U ban[23];void cycle7(int root,int v,int len,U mask){if(len==7){if(A[v]>>root&1)for(U b=mask;b;b&=b-1)ban[__builtin_ctz(b)]|=mask;return;}for(U b=A[v]&~mask&~((1u<<(root+1))-1);b;b&=b-1){int i=__builtin_ctz(b);cycle7(root,i,len+1,mask|(1u<<i));}}
int ell(int i){return FULL^(i<22?1u<<i:0);}
bool normbad(U S,int u,int v){if(parity(S))S^=ALL;int k=__builtin_popcount(S),e=0;for(U b=S;b;b&=b-1)e+=__builtin_popcount(A[__builtin_ctz(b)]&S);e/=2;int upper=21*(k*k/4-(k/2%2)),lower=5*k*(k-1)+6*e+2*((S>>u&1)&&(S>>v&1));if(k==2||lower>upper)return true;return false;}
int main(int argc,char**argv){ifstream f(argv[1]);ofstream o(argv[2]);string l;long long n=0,raw=0,rankok=0,gaussok=0,normok=0,graphs=0,check=0;map<int,long long>BR,NR;auto st=chrono::steady_clock::now();while(f>>l){fill(A,A+23,0);int q=0;for(int j=1;j<23;j++)for(int i=0;i<j;i++,q++)if((l[1+q/6]-63)>>(5-q%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}deg=0;for(int i=0;i<23;i++){if(parity(A[i]))deg|=1u<<i;ban[i]=(1u<<i)|A[i];for(U b=A[i];b;b&=b-1)ban[i]|=A[__builtin_ctz(b)];}for(int i=0;i<23;i++)cycle7(i,i,1,1u<<i);
for(int i=0;i<22;i++){K[i]=0;for(int j=0;j<22;j++)if(i!=j&&(1^((deg>>i)&1)^((deg>>j)&1)^((A[i]>>j)&1)))K[i]|=1u<<j;}
U qm=deg&FULL;auto D=decomp(K,qm);BR[D.r]++;int typ[23]={},qv[23];U dual[23]={};for(int u=0;u<23;u++){U e=ell(u);for(int k=0;k<(int)D.rad.size();k++)typ[u]|=parity(e&D.rad[k])<<k;for(int k=0;k<D.r;k+=2){if(parity(e&D.sym[k+1]))dual[u]^=D.sym[k];if(parity(e&D.sym[k]))dual[u]^=D.sym[k+1];}qv[u]=quad(K,qm,dual[u]);}
int amp=1<<(22-D.r/2);auto gs=[&](int h,int q){return h==D.qr?(D.af^q?-amp:amp):0;};
long long pass=0;vector<pair<int,int>> out;
for(int u=0;u<23;u++)for(int v=u+1;v<23;v++)if(!(ban[u]>>v&1)){raw++;int a=typ[u],b=typ[v],p=parity(U(ell(u))&dual[v]);int r=D.r;if(a&&b&&a!=b)r+=2;else if(!a&&!b&&p)r-=2;if(r>20)continue;rankok++;
int G=(gs(0,0)+gs(a,qv[u])+gs(b,qv[v])-gs(a^b,qv[u]^qv[v]^p))/2;
if(r==20&&G!=-4096)continue;gaussok++;
if(r==20){U M[22];U eu=ell(u),ev=ell(v);for(int i=0;i<22;i++)M[i]=K[i]^((eu>>i&1)?ev:0)^((ev>>i&1)?eu:0);U Q=qm^(eu&ev);Dec E=decomp(M,Q);assert(E.r==20&&E.af&&E.qr==0&&E.rad.size()==2);check++;if(normbad(E.rad[0],u,v)||normbad(E.rad[1],u,v)||normbad(E.rad[0]^E.rad[1],u,v))continue;}
normok++;NR[r]++;pass++;out.push_back({u,v});
}
if(pass){graphs++;o<<n<<" "<<pass;for(auto [u,v]:out)o<<" "<<(23*u+v);o<<"\n";}n++;
if(n%20000==0)cerr<<n<<" graph types, raw "<<raw<<" remaining "<<normok<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";}
cout<<"graphs "<<n<<" with remaining placement "<<graphs<<" raw "<<raw<<" rank "<<rankok<<" gauss "<<gaussok<<" norm "<<normok<<" direct checks "<<check<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";for(auto[r,c]:BR)cout<<"base rank "<<r<<" graphs "<<c<<"\n";for(auto[r,c]:NR)cout<<"updated rank "<<r<<" placements "<<c<<"\n";}
