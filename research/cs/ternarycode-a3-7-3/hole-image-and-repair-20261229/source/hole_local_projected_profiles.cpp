// Exact enumeration of a relaxation of integer radial profiles about any vertex.
// Necessary shell inequalities from disjoint radius-one balls.
#include<bits/stdc++.h>
using namespace std;int S[8]={1,14,84,280,560,672,448,128};int d[8];uint64_t counts[3]={};set<array<int,5>> P;
int h(int i){return S[i]-(i+1)*d[i]-(i?2*(8-i)*d[i-1]:0)-(i<7?(i+1)*d[i+1]:0);}
int main(){for(int cat=0;cat<3;cat++){d[0]=cat==0;d[1]=cat==1;for(d[2]=0;d[2]<=7-7*d[0]-d[1];d[2]++)for(d[3]=0;d[3]<=28;d[3]++){if(h(1)<0||h(2)<0)continue;for(d[4]=0;d[4]<=70;d[4]++){if(h(3)<0)continue;for(d[5]=0;d[5]<=100;d[5]++){if(h(4)<0)continue;int rem=100-accumulate(d,d+6,0);for(d[6]=max(0,rem-16);d[6]<=rem;d[6]++){d[7]=rem-d[6];if(h(5)<0||h(6)<0||h(7)<0)continue;counts[cat]++;P.insert({cat,d[2],d[3],d[6],d[7]});}}}}cerr<<cat<<" "<<counts[cat]<<endl;}for(auto p:P){for(int x:p)cout<<x<<" ";cout<<"\n";}cerr<<"distinct projected profiles "<<P.size()<<endl;}
