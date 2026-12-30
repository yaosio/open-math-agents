// Exact necessary integer moment constraints for the R=2 global branch.
// Two disjoint triples each have one five-cell at 000. The other triple
// cells are 3/4. Each high 34-section has one 5, five 4s, three 3s in
// its marked pair table, hence two incident pair intersections cannot
// both be 11; all 3 pair intersections are 11/12 with at most one 11.
// Thus each zero-count histogram is exactly one of the two rows below.
#include<bits/stdc++.h>
using namespace std;using A=array<int,4>;A hist[2]={{28,47,20,5},{29,45,21,5}};int T[4][4];long long n[2][2],valid=0;int C2(int x){return x*(x-1)/2;}map<string,pair<int,int>>env;map<pair<int,int>,long long> hist00;long long n33[2];
void record(int a,int b){int xy=0,xxy=0,xyy=0;for(int i=0;i<4;i++)for(int j=0;j<4;j++){xy+=i*j*T[i][j];xxy+=C2(i)*j*T[i][j];xyy+=i*C2(j)*T[i][j];}if(xy<81||xy>108||xxy<27||xxy>36||xyy<27||xyy>36)return;
 // The zA=3 special 5-code on 4 remaining coords has every 2-fixed-\n // coordinate cell at most 1, and single-coordinate 0-cell at most3.
 int sa=0,sb=0,pa=0,pb=0;for(int i=0;i<4;i++){sa+=i*T[3][i];sb+=i*T[i][3];pa+=C2(i)*T[3][i];pb+=C2(i)*T[i][3];}if(sa>9||sb>9||pa>3||pb>3||T[3][3]>1)return;
 // Each A/B high-pair joint zero count (9 cross pair cells) is within9..12.
 // For each mixed triple (3*3 each direction) exactly3 or4, above. No
 // requirement of realizability is assumed for the remaining aggregate tables.
 ++n[a][b];++valid;++n33[T[3][3]];hist00[{a+b,T[0][0]}]++;
 auto add=[&](string s,int v){auto it=env.find(s);if(it==env.end())env[s]={v,v};else it->second={min(it->second.first,v),max(it->second.second,v)};};add("outside00",T[0][0]);add("cross_pair",xy);add("AAB",xxy);add("ABB",xyy);add("A5_Bzeros",sa);add("B5_Azeros",sb);for(int i=0;i<4;i++)for(int j=0;j<4;j++)add("cell"+to_string(i)+to_string(j),T[i][j]);}
void rows(int row,int a,int b,A col){if(row==3){if(accumulate(col.begin(),col.end(),0)!=hist[a][3])return;for(int j=0;j<4;j++)T[3][j]=col[j];record(a,b);return;}int s=hist[a][row];for(int i=0;i<=min(s,col[0]);i++)for(int j=0;j<=min(s-i,col[1]);j++)for(int k=0;k<=min(s-i-j,col[2]);k++){int z=s-i-j-k;if(z>col[3])continue;T[row][0]=i;T[row][1]=j;T[row][2]=k;T[row][3]=z;rows(row+1,a,b,A{col[0]-i,col[1]-j,col[2]-k,col[3]-z});}}
int main(){for(int a=0;a<2;a++)for(int b=0;b<2;b++){rows(0,a,b,hist[b]);cout<<"hist "<<a<<" "<<b<<" tables "<<n[a][b]<<endl;}cout<<"total "<<valid<<" core intersection0 "<<n33[0]<<" intersection1 "<<n33[1]<<endl;for(auto [s,b]:env)cout<<s<<" "<<b.first<<" "<<b.second<<"\n";for(auto [k,v]:hist00)cout<<"outside-hist "<<k.first<<" "<<k.second<<" "<<v<<"\n";}
