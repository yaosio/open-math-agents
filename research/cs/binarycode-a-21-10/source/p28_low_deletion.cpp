// Exact deletion witnesses on low-degree-rich subsets, no expensive general
// connected-subset enumeration. Keep all cases without a found witness.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;int main(int argc,char**argv){ifstream f(argv[1]);ofstream o(argv[2]),cert(argv[3]);string g;long long idx=0,keep=0;map<int,long long>counts;auto st=chrono::steady_clock::now();while(f>>g){U A[21]={},low=0,leaf=0;int p=0,d[21];for(int j=1;j<21;j++)for(int i=0;i<j;i++,p++)if((g[1+p/6]-63)>>(5-p%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}for(int i=0;i<21;i++){d[i]=3-__builtin_popcount(A[i]);if(d[i])low|=1u<<i;if(d[i]>=2)leaf|=1u<<i;}
 U bad=0;if(__builtin_popcount(leaf)>=2){U a=leaf&-leaf,b=(leaf^a)&-(leaf^a);bad=a|b;}
 if(!bad&&leaf){int i=__builtin_ctz(leaf);if(A[i]&low)bad=leaf|((A[i]&low)&-(A[i]&low));}
 vector<pair<U,int>> ls;for(U S=low;S;S=(S-1)&low){int k=__builtin_popcount(S),D=k+__builtin_popcount(S&leaf),e=0;for(U b=S;b;b&=b-1)e+=__builtin_popcount(A[__builtin_ctz(b)]&S);ls.push_back({S,D+e/2});}
 // Check full low subsets first, then add up to two/three high vertices
 // if their maximum possible edge contribution could reach target.
 U high=((1u<<21)-1)^low;
 for(int k:{4,6,8}){if(bad)break;int threshold=(k==4?7:k==6?10:13);
 for(auto [S,val]:ls){int s=__builtin_popcount(S),D=s+__builtin_popcount(S&leaf),need=k-s;
 if(need<0||need>3||D<(k==4?4:k==6?5:6))continue;
 if(need==0){if(val>=threshold){bad=S;break;}continue;}
 // Adding h high nodes can increase induced edge count by at most 3h.
 if(val+3*need<threshold)continue;
 int inc[21];for(U b=high;b;b&=b-1){int j=__builtin_ctz(b);inc[j]=__builtin_popcount(A[j]&S);}
 for(U b=high;b&&!bad;b&=b-1){int i=__builtin_ctz(b);U I=1u<<i;
 if(need==1){if(val+inc[i]>=threshold)bad=S|I;continue;}
 for(U c=b&(b-1);c&&!bad;c&=c-1){int j=__builtin_ctz(c);U J=1u<<j;int e=val+inc[i]+inc[j]+bool(A[i]&J);
 if(need==2){if(e>=threshold)bad=S|I|J;continue;}
 for(U w=c&(c-1);w&&!bad;w&=w-1){int t=__builtin_ctz(w);U T=1u<<t;if(e+inc[t]+bool(A[i]&T)+bool(A[j]&T)>=threshold)bad=S|I|J|T;}
 }}
 if(bad)break;
 }}
 if(bad){cert<<idx<<" "<<bad<<"\n";counts[__builtin_popcount(bad)]++;}else{o<<g<<"\n";keep++;}idx++;
 if(idx%500000==0)cerr<<idx<<" kept "<<keep<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";
}cout<<"graphs "<<idx<<" retained "<<keep<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";for(auto[k,c]:counts)cout<<"deletion "<<k<<" count "<<c<<"\n";}
