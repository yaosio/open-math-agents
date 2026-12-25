#include<bits/stdc++.h>
using namespace std;
bool bad(int a,int b){return max(__builtin_popcount((unsigned)(a&~b)),__builtin_popcount((unsigned)(b&~a)))<=1;}
int main(int ac,char**av){int n=atoi(av[1]),M=atoi(av[2]),seed=atoi(av[3]),steps=atoi(av[4]);int N=1<<n;mt19937 r(seed);vector<vector<int>>nb(N);for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(bad(i,j)){nb[i].push_back(j);nb[j].push_back(i);}
vector<int>cnt(N),ix(N),tabu(N),A;vector<bool>in(N);vector<vector<int>>B(M+1);int E=0,best=INT_MAX;
for(int i=0;i<N;i++){ix[i]=B[0].size();B[0].push_back(i);}
auto move=[&](int x,int d){int c=cnt[x],j=ix[x];int v=B[c].back();B[c][j]=v;ix[v]=j;B[c].pop_back();cnt[x]+=d;c=cnt[x];ix[x]=B[c].size();B[c].push_back(x);};
auto add=[&](int x){E+=cnt[x];in[x]=true;A.push_back(x);for(int q:nb[x])move(q,1);};auto del=[&](int x){E-=cnt[x];in[x]=false;auto p=find(A.begin(),A.end(),x);*p=A.back();A.pop_back();for(int q:nb[x])move(q,-1);};
auto choose=[&](int it){for(int c=0;c<=M;c++)if(!B[c].empty()){auto&v=B[c];int k=r()%v.size();for(int j=0;j<(int)v.size();j++){int x=v[(k+j)%v.size()];if(!in[x]&&(tabu[x]<=it||E+c<best))return x;}}return -1;};
if(ac>5){ifstream f(av[5]);string s;while(f>>s)add(stoi(s,nullptr,2));}while((int)A.size()>M)del(A.back());while((int)A.size()<M){int x=choose(0);assert(x>=0);add(x);}vector<int>inc=A;
auto t=chrono::steady_clock::now();int last=0;
for(int i=0;i<steps;i++){
 if(E<best){best=E;inc=A;last=i;cout<<"E "<<best<<" step "<<i<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;if(!E){ofstream o("seed-"+to_string(n)+"-"+to_string(M)+"-"+to_string(seed)+".txt");for(int x:A){for(int j=n-1;j>=0;j--)o<<(x>>j&1);o<<"\n";}return 0;}}
 int c=0,x=-1,nt=0;for(int a:A)if(cnt[a]>c){c=cnt[a];x=a;nt=1;}else if(cnt[a]==c&&r()%++nt==0)x=a;
 if(i%17==0)x=A[r()%A.size()];
 del(x);int y=choose(i);if(y<0)y=x;add(y);tabu[x]=i+7+r()%18;
 if(i-last>50000&&i%50000==0){while(!A.empty())del(A.back());for(int v:inc)add(v);for(int j=0;j<5;j++){int x=A[r()%A.size()];del(x);int y;do y=r()%N;while(in[y]);add(y);}}
}
cout<<"DONE best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
