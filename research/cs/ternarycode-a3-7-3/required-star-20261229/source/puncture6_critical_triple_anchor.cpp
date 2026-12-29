// Every critical support containing the forced shared-port triangle
// 000000,110000,101000, with all three anchor literals removed.
#include<bits/stdc++.h>
using namespace std;constexpr int N=729;int F[N][6],D[N][N];
int main(){for(int x=0;x<N;x++){int q=x;for(int j=5;j>=0;j--)F[x][j]=q%3,q/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++)for(int k=0;k<6;k++)D[i][j]+=F[i][k]!=F[j][k];
 unordered_set<string>cuts[9];for(auto fn:{"/tmp/a373-puncture6-critical-canon.txt","/tmp/a373-puncture6-critical8-canon.txt"}){ifstream f(fn);int k;long long orbit;while(f>>k>>orbit){vector<int>V(k);for(int&i:V)f>>i;if(k<6)continue;for(int a:V)for(int b:V)if(D[a][b]==2)for(int c:V)if(D[a][c]==2&&D[b][c]==2){vector<int>p;for(int j=0;j<6;j++)if(F[a][j]!=F[b][j]&&F[b][j]==F[c][j])p.push_back(j);if(p.size()!=1)continue;for(int j=0;j<6;j++)if(F[a][j]!=F[b][j]&&F[a][j]==F[c][j])p.push_back(j);assert(p.size()==2);for(int j=0;j<6;j++)if(F[a][j]==F[b][j]&&F[a][j]!=F[c][j])p.push_back(j);assert(p.size()==3);for(int j=0;j<6;j++)if(F[a][j]==F[b][j]&&F[a][j]==F[c][j])p.push_back(j);assert(p.size()==6);
  int base[8][6];for(int i=0;i<k;i++)for(int j=0;j<6;j++){int h=p[j],d=(F[V[i]][h]-F[a][h]+3)%3,e=(F[b][h]-F[a][h]+3)%3;if(!e)e=(F[c][h]-F[a][h]+3)%3;base[i][j]=d*(e?e:1)%3;}
  array<int,3>q={3,4,5};do{for(int m=0;m<8;m++){vector<int>R;for(int i=0;i<k;i++){int y=0;for(int j=0;j<3;j++)y=3*y+base[i][j];for(int j:q)y=3*y+base[i][j]*((m>>(j-3)&1)?2:1)%3;R.push_back(y);}sort(R.begin(),R.end());assert(R[0]==0&&binary_search(R.begin(),R.end(),324)&&binary_search(R.begin(),R.end(),270));string s;for(int x:R)if(x!=0&&x!=324&&x!=270)s.push_back(char(x&255)),s.push_back(char(x>>8));cuts[k].insert(s);}}while(next_permutation(q.begin(),q.end()));
 }}}
 ofstream out("/tmp/a373-puncture6-critical-triple.cnf");for(int k=6;k<=8;k++){for(auto&s:cuts[k]){for(size_t i=0;i<s.size();i+=2){int x=(unsigned char)s[i]+256*(unsigned char)s[i+1];out<<-x-1<<" ";}out<<"0\n";}cout<<"size "<<k<<" triple anchor "<<cuts[k].size()<<endl;}
}
