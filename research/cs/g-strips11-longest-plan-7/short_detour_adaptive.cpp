// Adaptive conditional star partitions and fractional triangle covers.
// For each fixed selected helper's two full guard rows, choose the best
// disjoint singleton/pair/triangle grouping BEFORE averaging.
// Finner/Hölder: for events E12,E13,E23 on independent rows X1,X2,X3,
// Pr(all)<=sqrt(Pr(E12)Pr(E13)Pr(E23)). Round the count upward exactly.
#include <bits/stdc++.h>
using namespace std;using U=__uint128_t;using W=uint64_t;
string str(U x){if(!x)return"0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
U ceilroot(U n){if(!n)return 0;U x=(U)sqrtl((long double)n);while(x*x<n)++x;while(x&&((x-1)*(x-1)>=n))--x;return x;}
int main(){const int F=730;W single[100],pair[784][2];ifstream a("short-detour-singleaux-table.txt"),b("short-detour-twoaux-table.txt");for(auto&x:single)a>>x;for(auto&r:pair)b>>r[0]>>r[1];assert(a&&b);
 int proj[F][32]{};for(int z=0;z<F;z++){int d[6],v=z;for(auto&x:d){x=v%3;v/=3;}for(int s=1;s<32;s++){int k=__builtin_popcount((unsigned)s);if(k>2)continue;int c=k==1?d[0]:9*d[0],p=1;bool un=z==729;for(int j=0;j<5;j++)if(s>>j&1){if(k==1)c+=3*d[j+1];else{c+=p*d[j+1];p*=3;}}else if(d[j+1]==1)un=true;proj[z][s]=un?(k==1?9:27):c;}}
 U totals[2][3][6]{};U base=U(F)*F;
 for(int x=0;x<F;x++)for(int y=0;y<F;y++){
  if(!x&&!y)continue;
  for(int budget=0;budget<2;budget++){U cost[32]{},dp[32]{};dp[0]=1;
   for(int s=1;s<32;s++){int k=__builtin_popcount((unsigned)s);if(k==1)cost[s]=single[proj[x][s]*10+proj[y][s]];if(k==2)cost[s]=pair[proj[x][s]*28+proj[y][s]][budget];if(k==3){U z=1;for(int t=s;t;t&=t-1){int e=t&-t;z*=cost[s^e];}cost[s]=ceilroot(z);}}
   for(int s=1;s<32;s++){dp[s]=~U(0);int bit=s&-s;for(int t=s;t;t=(t-1)&s)if((t&bit)&&__builtin_popcount((unsigned)t)<=3)dp[s]=min(dp[s],cost[t]*dp[s^t]);}
   for(int m=1;m<=5;m++){U v=dp[(1<<m)-1];if(x&&y)totals[budget][0][m]+=v;if(y)totals[budget][1][m]+=v;if(x)totals[budget][2][m]+=v;}
  }
 }
 for(int budget=0;budget<2;budget++)for(int status=0;status<3;status++)for(int m=1;m<=5;m++){U den=1;for(int i=0;i<2+2*m;i++)den*=F;cout<<budget<<" "<<status<<" "<<m<<" "<<str(totals[budget][status][m])<<" "<<str(den)<<" "<<setprecision(12)<<(long double)totals[budget][status][m]/den<<"\n";}
}
