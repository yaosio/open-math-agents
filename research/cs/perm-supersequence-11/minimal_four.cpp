// Enumerate MINIMAL four-insertion completions of the original six missing
// permutations: choose one failing permutation, branch only on insertions
// that advance its greedy automaton, and use suffix LCS to bound necessary
// remaining insertions. Stop on any complete subset of size <=3; thus this
// does not cover four-insertion supersets of complete triples.
#define main repair_three_witness_main
#include "repair_witness_lib.cpp"
#undef main
vector<array<int,11>> MP;unordered_set<string>visited[5];long long nodes=0,complete4=0,complete3=0,branches=0,cap;bool stop=false,found=false;auto st=chrono::steady_clock::now();
int progress(vector<int>const&w,array<int,11>const&p){int k=0;for(int x:w)if(k<11&&x==p[k])k++;return k;}
int needLCS(vector<int>const&w,array<int,11>const&p){int d[12]{};for(int x:w){int z=0;for(int i=1;i<=11;i++){int old=d[i];if(x==p[i-1])d[i]=max(d[i],z+1);d[i]=max(d[i],d[i-1]);z=old;}}return 11-d[11];}
int onecount(vector<int>const&w,array<int,11>const&p){int L=w.size(),F[12],G[12];F[0]=0;for(int i=0;i<11;i++){int j=F[i];while(j<L&&w[j]!=p[i])j++;F[i+1]=j+1;}G[11]=L;for(int i=10;i>=0;i--){int j=G[i+1]-1;while(j>=0&&w[j]!=p[i])j--;G[i]=j;}int s=0;for(int i=0;i<11;i++)s+=max(0,G[i+1]-F[i]+1);return s;}
void gen(vector<int>const&w,vector<int>const&id,int t);
void repairP(vector<int>const&w,vector<int>const&id,int t,array<int,11>const&p){
 // Scan the *current* word once, interposing only next-needed symbols
 // at monotonically nondecreasing gaps. Only such new occurrences can
 // belong to a minimal repair for p.
 int L=w.size(),need[128][12]{};for(int k=0;k<=11;k++)need[L][k]=11-k;
 for(int i=L-1;i>=0;i--)for(int k=10;k>=0;k--){need[i][k]=need[i+1][k];if(w[i]==p[k])need[i][k]=min(need[i][k],need[i+1][k+1]);need[i][k]=min(need[i][k],1+need[i][k+1]);}
 vector<pair<int,int>>ins;
 auto dfs=[&](auto&&self,int gap,int k,int used)->void{
  if(stop||found)return;
  if(k==11){if(!used)return;branches++;auto v=w,I=id;int off=0;for(auto[g,x]:ins){v.insert(v.begin()+g+off,x);I.insert(I.begin()+g+off,-1);off++;}gen(v,I,t+used);return;}
  if(need[gap][k]>4-t-used)return;
  // Useful insertion at this gap, exactly next symbol of p.
  if(t+used<4){int x=p[k]; // if next existing symbol already matches, adding
   // an immediately adjacent identical symbol is redundant for all
   // permutations; cannot be needed in a minimal augmentation.
   if(true){
    ins.emplace_back(gap,x);self(self,gap,k+1,used+1);ins.pop_back();
   }
  }
  if(gap<L)self(self,gap+1,k+(w[gap]==p[k]),used);
 };
 dfs(dfs,0,0,0);
}
void gen(vector<int>const&w,vector<int>const&id,int t){
 if(stop||found)return;if(!visited[t].insert(str(w)).second)return;
 if(++nodes>cap){stop=true;return;}
 int chosen=-1,most=-1,few=INT_MAX;
 for(int i=0;i<(int)MP.size();i++)if(progress(w,MP[i])<11){if(t==4)return;int d=needLCS(w,MP[i]);if(d>4-t)return;int c=onecount(w,MP[i]);if(d>most||(d==most&&c<few)){chosen=i;most=d;few=c;}}
 if(chosen<0){if(t==4){complete4++;if(deletions(w,id,4))found=true;}else complete3++;return;}
 repairP(w,id,t,MP[chosen]);
 if(nodes%100000==0)cout<<"nodes "<<nodes<<" branches "<<branches<<" complete4 "<<complete4<<" smaller "<<complete3<<" delnodes "<<delnodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
int main(int ac,char**av){ifstream f(av[1]);vector<int>w;for(int x;f>>x;)w.push_back(x-1);ifstream h(av[2]);for(string s;h>>s;){array<int,11>p;for(int i=0;i<11;i++)p[i]=s[i]-'A';MP.push_back(p);}cap=atoll(av[3]);seed(w);vector<int>id(w.size());iota(id.begin(),id.end(),0);gen(w,id,0);cout<<(found?"FOUND":stop?"UNKNOWN":"EXACT minimal-four branches done")<<" nodes "<<nodes<<" branches "<<branches<<" complete4 "<<complete4<<" smaller "<<complete3<<" deletion nodes "<<delnodes<<" full "<<tests<<" fast "<<fast<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
