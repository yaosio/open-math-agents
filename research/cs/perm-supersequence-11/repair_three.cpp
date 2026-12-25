// Exact three insertions: enumerate first two, intersect gap intervals
// of all remaining originally missing permutations to obtain ANY feasible
// third insertions, not a Cartesian product of positions and symbols.
// Then recursively try only deletions with zero exact mandatory count.
#define main deletion_profile_main
#include "deletion_profile.cpp"
#undef main
uint8_t trans[32][102][102][12];long long delnodes=0;unordered_set<string>delSeen[4];
bool deletions(vector<int>const&v,int k){if(!k){assert(P.missing(v)==0);ofstream o("answer-three-edit.txt");for(int a:v)o<<a+1<<" ";o<<"\n";return true;}if(!delSeen[k].insert(canon(v)).second)return false;delnodes++;auto D=P.run(v);
 for(int j=0;j<(int)v.size();j++)if(!D[j]){auto z=v;z.erase(z.begin()+j);if(deletions(z,k-1))return true;}return false;}
int main(int ac,char**av){ifstream f(av[1]);vector<int>w;for(int x;f>>x;)w.push_back(x-1);int L=w.size();ifstream h(av[2]);vector<array<int,11>>M;for(string s;h>>s;){assert(s.size()==11);array<int,11>p;for(int i=0;i<11;i++)p[i]=s[i]-'A';M.push_back(p);}assert(M.size()==P.missing(w)&&M.size()<=32);
 for(int i=0;i<(int)M.size();i++)for(int p=0;p<=L;p++)for(int k=0;k<=11;k++){int z=k;trans[i][p][p][k]=z;for(int q=p+1;q<=L;q++){if(z<11&&w[q-1]==M[i][z])z++;trans[i][p][q][k]=z;}}
 auto t=chrono::steady_clock::now();long long tested=0,feasiblePairs=0,augmented=0;unordered_set<string>seen;
 for(int p=0;p<=L;p++)for(int q=p;q<=L;q++)for(int x=0;x<11;x++)for(int y=0;y<11;y++){
  if(p==q&&x==y)continue;tested++;int bads[32],nb=0;
  for(int i=0;i<(int)M.size();i++){int k=trans[i][0][p][0];if(k<11&&M[i][k]==x)k++;k=trans[i][p][q][k];if(k<11&&M[i][k]==y)k++;if(trans[i][q][L][k]!=11)bads[nb++]=i;}
  if(!nb){cerr<<"unexpected 2-insertion solution"<<endl;return 1;}
  auto v=w;v.insert(v.begin()+p,x);v.insert(v.begin()+q+1,y);int l[11],r[11];fill(l,l+11,q+2);fill(r,r+11,L+2);int possible=2047;
  for(int b=0;b<nb&&possible;b++){auto &P0=M[bads[b]];int F[12],G[12];F[0]=0;for(int i=0;i<11;i++){int j=F[i];while(j<L+2&&v[j]!=P0[i])j++;F[i+1]=j+1;}
   G[11]=L+2;for(int i=10;i>=0;i--){int j=G[i+1]-1;while(j>=0&&v[j]!=P0[i])j--;G[i]=j;}
   for(int i=0;i<11;i++){int z=P0[i];if(!(possible>>z&1))continue;l[z]=max(l[z],F[i]);r[z]=min(r[z],G[i+1]);if(l[z]>r[z])possible&=~(1<<z);}
  }
  if(!possible)continue;feasiblePairs++;
  for(int z=0;z<11;z++)if(possible>>z&1)for(int j=l[z];j<=r[z];j++){if((j&&v[j-1]==z)||(j<int(v.size())&&v[j]==z))continue;auto u=v;u.insert(u.begin()+j,z);augmented++;
   if(deletions(u,3)){cout<<"FOUND pairs "<<tested<<" feasible "<<feasiblePairs<<" complete "<<augmented<<" delnodes "<<delnodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;}
  }
  if(feasiblePairs%1000==0)cout<<"progress pairs "<<tested<<" feasible "<<feasiblePairs<<" complete "<<augmented<<" delnodes "<<delnodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"EXACT no radius3 repair: pairs "<<tested<<" feasible "<<feasiblePairs<<" complete augmentations "<<augmented<<" deletion nodes "<<delnodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
