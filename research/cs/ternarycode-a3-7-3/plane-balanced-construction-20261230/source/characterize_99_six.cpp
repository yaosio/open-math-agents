// Score known 99-code candidates by monotone necessary 100-projection constraints.
// Not a decision on arbitrary repairs or nonexistence.
#include<bits/stdc++.h>
using namespace std;int W[2187][7],P[27][3],D[27][27];vector<array<int,3>>pr;
int main(){for(int i=0;i<2187;i++){int x=i;for(int j=6;j>=0;j--){W[i][j]=x%3;x/=3;}}
for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--){P[i][j]=x%3;x/=3;}}for(int i=0;i<27;i++)for(int j=0;j<27;j++)for(int k=0;k<3;k++)D[i][j]+=P[i][k]!=P[j][k];
for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int c=b+1;c<7;c++)pr.push_back({a,b,c});
int n;cin>>n;map<int,int>hist,ht,hm,exh,tot6,max6,top;map<pair<int,int>,int>joint;vector<pair<int,int>>rank;
for(int k=0;k<n;k++){vector<int>C(99);for(int &i:C){cin>>i;assert(i>=0&&i<2187);}assert(set<int>(C.begin(),C.end()).size()==99);
int bad=0,h4=0,six=0,h3=0,badmargin=0,totalheavy=0,heavymax=0,totalexcess=0,t6sum=0,t6max=0,topsize=0;for(int j=0;j<7;j++){int u[3]={};for(int i:C)u[W[i][j]]++;for(int t:u)if(t<25||t>38)badmargin++;}
for(auto p:pr){int count[27]={};for(int i:C)count[9*W[i][p[0]]+3*W[i][p[1]]+W[i][p[2]]]++;
vector<int>H;int s6=0;for(int i=0;i<27;i++){if(count[i]>=7)H.push_back(i);if(count[i]>=6)s6++;}
int h=H.size(),U=0,um=0,e=0;for(int i:H)e+=count[i]-7;
for(int i=0;i<27;i++){bool u=true;for(int j:H)if(D[i][j]<=1){u=false;break;}if(u){U++;um+=count[i];}}
t6sum+=s6;t6max=max(t6max,s6);for(int v:count)topsize=max(topsize,v);totalheavy+=h;heavymax=max(heavymax,h);totalexcess+=e;bool a=h>3,b=s6>12||(h>0&&s6>11)||(h==3&&U==11&&s6>10),c=h==3&&(U<11||U>12||e>0||(U==11&&um>54)||(U==12&&um>60));
if(a||b||c)bad++;h4+=a;six+=b;h3+=c;
}
bad+=badmargin;hist[bad]++;ht[totalheavy]++;tot6[t6sum]++;max6[t6max]++;top[topsize]++;hm[heavymax]++;exh[totalexcess]++;int e3=0;for(int a=0;a<99;a++)for(int b=a+1;b<99;b++){int d=0;for(int j=0;j<7;j++)d+=W[C[a]][j]!=W[C[b]][j];assert(d>=3);e3+=d==3;}joint[{totalheavy,e3}]++;rank.push_back({bad,k});cout<<k<<" "<<bad<<" heavy4 "<<h4<<" six "<<six<<" heavy3 "<<h3<<" marginal "<<badmargin<<" totalheavy "<<totalheavy<<" maxheavy "<<heavymax<<" excess "<<totalexcess<<" E3 "<<e3<<"\n";}
sort(rank.begin(),rank.end());cerr<<"hist";for(auto[a,b]:hist)cerr<<" "<<a<<":"<<b;cerr<<"\n";
cerr<<"heavy total";for(auto[a,b]:ht)cerr<<" "<<a<<":"<<b;cerr<<"\nheavy max";for(auto[a,b]:hm)cerr<<" "<<a<<":"<<b;cerr<<"\nexcess";for(auto[a,b]:exh)cerr<<" "<<a<<":"<<b;cerr<<"\n";cerr<<"total6";for(auto[a,b]:tot6)cerr<<" "<<a<<":"<<b;cerr<<"\nmax6";for(auto[a,b]:max6)cerr<<" "<<a<<":"<<b;cerr<<"\ntopsize";for(auto[a,b]:top)cerr<<" "<<a<<":"<<b;cerr<<"\n";cerr<<"best";for(int j=0;j<min(20,n);j++)cerr<<" "<<rank[j].second<<":"<<rank[j].first;cerr<<"\n";
}
