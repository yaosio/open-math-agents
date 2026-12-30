// Exact count of possible integer histograms, NOT count of possible codes.
#include<bits/stdc++.h>
using namespace std;using L=long long;
L fl(L a,L b){assert(b>0);L q=a/b,r=a%b;if(r<0)--q;return q;}
L ce(L a,L b){return -fl(-a,b);}
bool restrictL(L coef,L rhs,L &lo,L &hi){if(coef>0)lo=max(lo,ce(rhs,coef));else if(coef<0)hi=min(hi,fl(-rhs,-coef));else if(rhs>0)return false;return lo<=hi;}
int main(){L l[5],h[5];for(int i=0;i<5;i++)cin>>l[i]>>h[i];int n;cin>>n;vector<array<L,6>>R(n);for(auto&r:R)for(L&v:r)cin>>v;array<L,6>F;for(L&v:F)cin>>v;L total=0,loops=0;for(L a=l[0];a<=h[0];a++)for(L b=l[1];b<=h[1];b++)for(L c=l[2];c<=h[2];c++){loops++;L rest=4950-a-b-c,lo=max(l[3],rest-h[4]),hi=min(h[3],rest-l[4]);if(lo>hi)continue;bool ok=true;for(auto&r:R)if(!restrictL(r[3]-r[4],r[5]-r[0]*a-r[1]*b-r[2]*c-r[4]*rest,lo,hi)){ok=false;break;}if(!ok)continue;L constant=F[0]*a+F[1]*b+F[2]*c+F[4]*rest+F[5],coef=F[3]-F[4];L L0=lo,H0=hi; // split S6=0 or >=576
 if(restrictL(coef,-constant,L0,H0)&&restrictL(-coef,constant,L0,H0))total+=H0-L0+1;
 if(restrictL(coef,576-constant,lo,hi))total+=hi-lo+1;
}cout<<"loops "<<loops<<" histograms "<<total<<"\n";}
