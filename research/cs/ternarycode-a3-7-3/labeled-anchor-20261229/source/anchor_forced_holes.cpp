// Necessary shell/coverage information for every fixed full eight-word
// anchor, including points no remaining compatible center can cover.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;using B=bitset<N>;int F[N][7],wt[N];B r1[N],r2[N],all;vector<int>neigh[N];
int main(){all.set();for(int x=0;x<N;x++){int q=x;for(int j=6;j>=0;j--)F[x][j]=q%3,q/=3;for(int d:F[x])wt[x]+=d!=0;}
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=0;for(int k=0;k<7;k++)d+=F[i][k]!=F[j][k];if(d<=1)r1[i].set(j);if(d<=2)r2[i].set(j);if(d==1)neigh[i].push_back(j);}
 array<int,8>A;int count=0,conflicts=0,maxhole=0;map<int,int>hist;long long forced=0,parforced=0;ofstream out("/tmp/a373-anchor-forced-holes.txt");auto st=chrono::steady_clock::now();
 while(cin>>A[0]){for(int j=1;j<8;j++)cin>>A[j];B used,ban;for(int x:A){assert(!(used&r1[x]).any());used|=r1[x];ban|=r2[x];}B avail=all&~ban,can=used;for(int i=avail._Find_first();i<N;i=avail._Find_next(i))can|=r1[i];B hole=~can;int h0=hole.count();forced+=h0;maxhole=max(maxhole,h0);hist[h0]++;
 // In ternary Hamming graph uncovered neighbors always have even parity.
 // If one neighbor bit remains unspecified, its required value is fixed.
 // Covered neighbors known from fixed eight codewords. Iterate exact
 // parity propagation; a conflict or hole count>687 refutes anchor.
 bool change=true,bad=false;while(change&&!bad){change=false;for(int i=0;i<N;i++){int n=0,u=-1;for(int j:neigh[i]){if(hole[j])n++;else if(!used[j]){if(u==-1)u=j;else{u=-2;break;}}}if(u==-2)continue;if(u==-1){if(n%2){bad=true;break;}}else{if(n%2)hole.set(u);else used.set(u);change=true;}}}
 if(hole.count()>687||used.count()>1500)bad=true;conflicts+=bad;parforced+=hole.count()-h0;count++;
 int ch[8]={},ca[8]={};for(int i=hole._Find_first();i<N;i=hole._Find_next(i))ch[wt[i]]++;for(int i=avail._Find_first();i<N;i=avail._Find_next(i))ca[wt[i]]++;
 out<<count-1<<" "<<h0<<" "<<hole.count()<<" "<<used.count()<<" "<<avail.count()<<" "<<bad;for(int j=0;j<8;j++)out<<" "<<ch[j];for(int j=0;j<8;j++)out<<" "<<ca[j];out<<"\n";
 }
 cout<<"anchors "<<count<<" forced holes total "<<forced<<" max "<<maxhole<<" parity additional "<<parforced<<" conflicts "<<conflicts<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<" hist";for(auto[k,v]:hist)cout<<" "<<k<<":"<<v;cout<<endl;
}
