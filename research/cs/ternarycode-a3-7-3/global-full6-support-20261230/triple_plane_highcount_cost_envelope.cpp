// Exact 3x3-plane occupancy cost envelope. Necessary inequalities only;
// row/column permutations preserve all conditions. Each row chosen sorted
// by lexicographic numeric key (symmetry), no restriction on column values.
#include <bits/stdc++.h>
using namespace std;
int f(int t){return (t-3)*(t-4)/2;}
struct Row {array<int,3>a;int s,c,hc;};
int main(){for(int H=4;H<=8;H++){
 vector<Row> R;
 for(int a=0;a<=H;a++)for(int b=0;b<=H;b++)for(int c=0;c<=H;c++)if(a+b+c<=18)
  R.push_back({{a,b,c},a+b+c,f(a)+f(b)+f(c),(a>=6)+(b>=6)+(c>=6)});
 int N=R.size();vector<vector<unsigned char>> ok(N,vector<unsigned char>(N));
 for(int i=0;i<N;i++)for(int j=i;j<N;j++){
  auto&x=R[i];auto&y=R[j];bool pass=x.s+y.s<=33;
  for(int k=0;k<3;k++){
   pass&=x.a[k]+y.a[k]<=18;
   if(x.a[k]>=7)pass&=y.a[k]<=9-x.a[k];
   if(y.a[k]>=7)pass&=x.a[k]<=9-y.a[k];
   if(x.a[k]>=7)for(int l=0;l<3;l++)if(l!=k)pass&=x.a[l]<=9-x.a[k];
   if(y.a[k]>=7)for(int l=0;l<3;l++)if(l!=k)pass&=y.a[l]<=9-y.a[k];
  }
  for(int k=0;k<3;k++)for(int l=k+1;l<3;l++){
   array<int,4>q={x.a[k],x.a[l],y.a[k],y.a[l]};int s=accumulate(q.begin(),q.end(),0),n6=0,n4=0,m=0;
   for(int v:q)n6+=(v>=6),n4+=(v>=4),m=max(m,v);
   pass&=s<=22;
   if(m>=7)pass&=s<=18;
   if(n6>=3&&n4==4)pass=false;
  }
  ok[i][j]=pass;
 }
 array<array<int,10>,39> best;for(auto&r:best)r.fill(-1);long long tested=0,valid=0;
 for(int i=0;i<N;i++)for(int j=i;j<N;j++)if(ok[i][j])for(int k=j;k<N;k++)if(ok[i][k]&&ok[j][k]){
  auto&x=R[i];auto&y=R[j];auto&z=R[k];int n=x.s+y.s+z.s;if(n<26||n>38)continue;
  int cost=x.c+y.c+z.c,hc=x.hc+y.hc+z.hc;if(cost<=best[n][hc])continue;tested++;
  array<int,9> a;copy(x.a.begin(),x.a.end(),a.begin());copy(y.a.begin(),y.a.end(),a.begin()+3);copy(z.a.begin(),z.a.end(),a.begin()+6);
  int col[3]={a[0]+a[3]+a[6],a[1]+a[4]+a[7],a[2]+a[5]+a[8]};if(*max_element(col,col+3)>18||n-*min_element(col,col+3)>33)continue;
  int seen=0;bool pass=true;
  for(int p=0;p<9;p++)if(a[p]>=6&&!(seen>>p&1)){
   int m=1<<p,todo=m;
   while(todo){int v=__builtin_ctz((unsigned)todo);todo&=todo-1;for(int q=0;q<9;q++)if(a[q]>=6&&(q/3==v/3||q%3==v%3)&&!(m>>q&1))m|=1<<q,todo|=1<<q;}
   seen|=m;if(__builtin_popcount((unsigned)m)>3){pass=false;break;}
  }
  if(!pass)continue;
  valid++;best[n][hc]=cost;
 }
 int M=-1;array<int,6>tr{};array<int,12>costmax;costmax.fill(-1);
 for(int a=26;a<=38;a++)for(int b=26;b<=38;b++){
  int c=100-a-b;if(c<26||c>38)continue;
  for(int i=0;i<=9;i++)for(int j=0;j<=9;j++)for(int k=0;k<=9;k++){
   if(i+j+k>11||best[a][i]<0||best[b][j]<0||best[c][k]<0)continue;
   int z=best[a][i]+best[b][j]+best[c][k];costmax[i+j+k]=max(costmax[i+j+k],z);if(z>M)M=z,tr={a,b,c,i,j,k};
  }
 }
 cout<<"H "<<H<<" rows "<<N<<" total cost upper with <=11 highs "<<M<<" section totals/counts";for(int x:tr)cout<<" "<<x;cout<<endl;
 cout<<"countcost "<<H;for(int x:costmax)cout<<" "<<x;cout<<endl;
 for(int n=26;n<=38;n++){cout<<"table "<<H<<" "<<n;for(int h=0;h<=9;h++)cout<<" "<<best[n][h];cout<<endl;}
}}
