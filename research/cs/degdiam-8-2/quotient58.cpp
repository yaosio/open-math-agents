// Enumerate admissible quotient multiplicity matrices for Z7 with 2 fixed points.
// Necessary degree, same-fiber and between-fiber path counts; no voltage labels yet.
#include<bits/stdc++.h>
using namespace std;
int M[8][8],rem[8],typ;long long nodes=0,leaves=0,pruned=0;set<string>canonical;
vector<vector<int>>perms;
bool selfok(int i){int d=M[i][i],p=2*d+d*(d-1)/2-d/2;
 for(int j=0;j<8;j++)if(j!=i)p+=M[i][j]*(M[i][j]-1);return p>=6;}
bool pairok(int i,int j){int p=M[i][j];for(int k=0;k<8;k++)p+=M[i][k]*M[k][j];return p>=7;}
string key(){string best;for(auto&p:perms){string z;for(int i=0;i<8;i++)for(int j=i;j<8;j++)z.push_back(char('0'+M[p[i]][p[j]]));if(best.empty()||z<best)best=z;}return best;}
void save(){leaves++;auto k=key();if(!canonical.insert(k).second)return;cout<<"case "<<typ<<" matrix "<<k<<"\n";}
void dfs(int i);
void row(int i,int j,int left){
 if(j==8){if(left)return;if(!selfok(i)){pruned++;return;}for(int a=0;a<i;a++)if(!pairok(a,i)){pruned++;return;}dfs(i+1);return;}
 int maxx=min(left,rem[j]);
 // Columns with indistinguishable earlier rows and original residual degree
 // can be permuted, so keep multiplicities nonincreasing within each class.
 for(int k=i+1;k<j;k++){bool same=true;for(int a=0;a<i;a++)if(M[a][j]!=M[a][k]){same=false;break;}
  if(same)maxx=min(maxx,M[i][k]);}
 int future=0;for(int k=j+1;k<8;k++)future+=rem[k];
 for(int x=max(0,left-future);x<=maxx;x++){M[i][j]=M[j][i]=x;rem[j]-=x;row(i,j+1,left-x);rem[j]+=x;M[i][j]=M[j][i]=0;}
}
void dfs(int i){nodes++;if(i==8){save();return;}int d=rem[i];for(int l=0;l<=d&&l<=6;l+=2){M[i][i]=l;row(i,i+1,d-l);M[i][i]=0;}}
int main(){for(typ=0;typ<3;typ++){
 memset(M,0,sizeof(M));for(int j=2;j<8;j++)M[0][j]=M[j][0]=M[1][j]=M[j][1]=1;
 if(typ==0)M[0][1]=M[1][0]=1;else{M[0][2]=M[2][0]=2;int b=typ==1?3:2;M[1][b]=M[b][1]=2;}
 for(int i=2;i<8;i++)rem[i]=8-M[i][0]-M[i][1];
 perms.clear();vector<int>p={2,3,4,5,6,7};do{vector<int>q={0,1};q.insert(q.end(),p.begin(),p.end());bool ok=true;for(int i=2;i<8;i++)if(M[0][i]!=M[0][q[i]]||M[1][i]!=M[1][q[i]])ok=false;if(ok)perms.push_back(q);}while(next_permutation(p.begin(),p.end()));
 long long before=nodes,bl=leaves;size_t bc=canonical.size();dfs(2);
 cerr<<"case "<<typ<<" nodes "<<nodes-before<<" labeled "<<leaves-bl<<" canonical "<<canonical.size()-bc<<" pruned cumulative "<<pruned<<"\n";
 }}
