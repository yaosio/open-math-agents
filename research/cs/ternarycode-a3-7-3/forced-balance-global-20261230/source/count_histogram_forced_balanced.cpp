// Exact count of possible integer histograms, NOT count of possible codes.
#include<bits/stdc++.h>
using namespace std;using L=long long;
L fl(L a,L b){assert(b>0);L q=a/b,r=a%b;if(r<0)--q;return q;}
L ce(L a,L b){return -fl(-a,b);}
bool restrictL(L coef,L rhs,L &lo,L &hi){if(coef>0)lo=max(lo,ce(rhs,coef));else if(coef<0)hi=min(hi,fl(-rhs,-coef));else if(rhs>0)return false;return lo<=hi;}
int main(int ac,char**av){L l[5],h[5];for(int i=0;i<5;i++)cin>>l[i]>>h[i];int n;cin>>n;vector<array<L,6>>R(n);for(auto&r:R)for(L&v:r)cin>>v;array<L,6>F;for(L&v:F)cin>>v;vector<vector<int>> P;int off=0,top=0;
 if(ac>1){ifstream f(av[1]);string line;map<int,pair<int,int>>env;while(getline(f,line)){istringstream q(line);string t;q>>t;if(t=="bound"){int b,l,h;q>>b>>l>>h;env[b]={l,h};}}assert(!env.empty());off=env.begin()->first;top=env.rbegin()->first;int maxB2=0;for(auto [k,v]:env)maxB2=max(maxB2,v.second);P.assign(maxB2+1,vector<int>(top-off+2));for(int B2=0;B2<=maxB2;B2++)for(int B1=off;B1<=top;B1++){auto it=env.find(B1);P[B2][B1-off+1]=P[B2][B1-off]+(it!=env.end()&&it->second.first<=B2&&B2<=it->second.second);}}
 vector<vector<pair<int,int>>> P3;
 if(ac>2){ifstream f(av[2]);string line;P3.assign(P.size(),vector<pair<int,int>>(top-off+1,{0,100000000}));while(getline(f,line)){istringstream q(line);string t;q>>t;if(t!="bound")continue;int b1,s,l,h;q>>b1>>s>>l>>h;assert(b1>=off&&b1<=top);
 for(int b2=0;b2<(int)P.size();b2++){auto &v=P3[b2][b1-off];v.first=max<int>(v.first,ce(5LL*(s*b2+l),9));v.second=min<int>(v.second,fl(5LL*(s*b2+h),9));}}}
 vector<vector<array<int,7>>> PV(top-off+1);if(ac>3){ifstream f(av[3]);string line;while(getline(f,line)){istringstream q(line);string t;q>>t;if(t!="pattern")continue;int b1,c0,c1,c2;q>>b1>>c0>>c1>>c2;array<int,7>v;for(int&i:v)q>>i;PV[b1-off].push_back(v);}
 for(auto &v:PV){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());vector<array<int,7>>keep;for(auto &x:v){bool dom=false;for(auto &y:v)if(x!=y){bool ok=true;for(int k=0;k<7;k++)if(y[k]>x[k]||y[k]%3!=x[k]%3){ok=false;break;}if(ok){dom=true;break;}}if(!dom)keep.push_back(x);}v=move(keep);}}
 auto binom=[](int n,int k){if(k<0||k>n)return 0;int r=1;for(int j=1;j<=k;j++)r=r*(n-j+1)/j;return r;};int K[8][8];for(int k=1;k<=7;k++)for(int d=0;d<=7;d++){int z=0;for(int j=0;j<=k;j++)z+=(j%2?-1:1)*(1<<(k-j))*binom(d,j)*binom(7-d,k-j);K[k][d]=z;}
 auto count=[&](L a,L b,L c,L l,L h)->L{if(l>h)return 0;if(P.empty())return h-l+1;L b2=6*a+3*b+c;if(b2<0||b2>=(L)P.size())return 0;L b1=4*a+3*b+2*c;l=max<L>(off,l+b1);h=min<L>(top,h+b1);if(l>h)return 0;if(P3.empty())return P[b2][h-off+1]-P[b2][l-off];int b3=4*a+b;L ret=0;auto &r=P3[b2];auto &q=P[b2];for(L x=l;x<=h;x++){auto [t,u]=r[x-off];if(q[x-off+1]<=q[x-off]||t>b3||b3>u)continue;if(ac<=3){ret++;continue;}
 L e6=x-(4*a+3*b+2*c),e7=4950-a-b-c-e6;array<int,7>F;bool ok=true;for(int k=1;k<=7;k++){L z=99*K[k][0]+2*(a*K[k][3]+b*K[k][4]+c*K[k][5]+e6*K[k][6]+e7*K[k][7]);if(z<0||z%6){ok=false;break;}F[k-1]=z/6;}if(!ok||(F[6]>0&&F[6]<16))continue;
 for(auto &p:PV[x-off]){bool good=true;for(int k=0;k<7;k++)if(F[k]<p[k]||(F[k]-p[k])%3){good=false;break;}if(good){ret++;break;}}
}return ret;};
L total=0,loops=0;map<int,L> balanced;auto addcount=[&](L a,L b,L c,L l,L h){L n=count(a,b,c,l,h);total+=n;balanced[max<L>(0,35-(4*a+b-4830))]+=n;};for(L a=l[0];a<=h[0];a++){L before=total;for(L b=l[1];b<=h[1];b++)for(L c=l[2];c<=h[2];c++){loops++;L rest=4950-a-b-c,lo=max(l[3],rest-h[4]),hi=min(h[3],rest-l[4]);if(lo>hi)continue;bool ok=true;for(auto&r:R)if(!restrictL(r[3]-r[4],r[5]-r[0]*a-r[1]*b-r[2]*c-r[4]*rest,lo,hi)){ok=false;break;}if(!ok)continue;L constant=F[0]*a+F[1]*b+F[2]*c+F[4]*rest+F[5],coef=F[3]-F[4];L L0=lo,H0=hi; // split S6=0 or >=576
 if(restrictL(coef,-constant,L0,H0)&&restrictL(-coef,constant,L0,H0))addcount(a,b,c,L0,H0);
 if(restrictL(coef,576-constant,lo,hi))addcount(a,b,c,lo,hi);
}cout<<"E3 "<<a<<" histograms "<<total-before<<"\n";}cout<<"loops "<<loops<<" histograms "<<total<<"\n";for(auto [q,n]:balanced)cout<<"forcedBalanced "<<q<<" histograms "<<n<<"\n";}
