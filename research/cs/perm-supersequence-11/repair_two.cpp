// Exact radius-two delete/insert repair around incomplete length-100 word.
// First add two symbols. Only six originally missing permutations need
// checking; every other permutation persists under insertion. If augmented
// word is complete, greedily-mandatory deletion profile finds every legal
// first and second deletion. This explores arbitrary noncontiguous edits.
#define main deletion_profile_main
#include "deletion_profile.cpp"
#undef main
uint8_t trans[32][102][102][12]; // missing-perm, start gap, end gap, progress
int main(int ac,char**av){ifstream f(av[1]);vector<int>w;for(int x;f>>x;)w.push_back(x-1);int L=w.size();ifstream h(av[2]);vector<array<int,11>>M;for(string s;h>>s;){assert(s.size()==11);array<int,11>p;for(int i=0;i<11;i++)p[i]=s[i]-'A';M.push_back(p);}assert(M.size()==P.missing(w)&&M.size()<=32);
 for(int i=0;i<(int)M.size();i++)for(int p=0;p<=L;p++)for(int k=0;k<=11;k++){int z=k;trans[i][p][p][k]=z;for(int q=p+1;q<=L;q++){if(z<11&&w[q-1]==M[i][z])z++;trans[i][p][q][k]=z;}}
 auto t=chrono::steady_clock::now();long long tested=0,survive=0,first=0,second=0;unordered_set<string>seen;
 for(int p=0;p<=L;p++)for(int q=p;q<=L;q++)for(int x=0;x<11;x++)for(int y=0;y<11;y++){
  if(p==q&&x==y)continue;tested++;bool ok=true;
  for(int i=0;i<(int)M.size();i++){int k=trans[i][0][p][0];if(k<11&&M[i][k]==x)k++;k=trans[i][p][q][k];if(k<11&&M[i][k]==y)k++;if(trans[i][q][L][k]!=11){ok=false;break;}}
  if(!ok)continue;survive++;auto v=w;v.insert(v.begin()+p,x);v.insert(v.begin()+q+1,y);if(!seen.insert(canon(v)).second)continue;
  auto D=P.run(v);first++;
  for(int j=0;j<(int)v.size();j++)if(!D[j]){
   auto z=v;z.erase(z.begin()+j);auto E=P.run(z);second++;
   for(int k=0;k<(int)z.size();k++)if(!E[k]){z.erase(z.begin()+k);assert(P.missing(z)==0);ofstream o("answer-two-edit.txt");for(int a:z)o<<a+1<<" ";o<<"\n";cout<<"FOUND "<<z.size()<<" tested "<<tested<<" complete augmentations "<<survive<<" first profiles "<<first<<" second "<<second<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;}
  }
  if(survive%1000==0)cout<<"progress survive "<<survive<<" first "<<first<<" second "<<second<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"EXACT no radius2 repair: tested "<<tested<<" all missing repaired "<<survive<<" unique first profiles "<<first<<" second profiles "<<second<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
