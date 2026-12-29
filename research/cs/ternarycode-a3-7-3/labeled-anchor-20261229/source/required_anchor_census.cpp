// Census mandatory eight-word anchor classes appearing in actual 99 codes.
// This is observational scope only; absent classes are NOT excluded for 100.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int F[729][6],W[2187][7],V[60],ix[729],P[2187][7],Z[2187][7];vector<array<int,60>>stab;vector<array<int,7>>stars;unordered_map<U,int>sid;struct Map{int id;uint32_t perm;};unordered_map<U,Map>lookup;vector<array<int,128>>labelCanon,labelId;int d2(int a,int b){int d=0;for(int j=0;j<6;j++)d+=F[a][j]!=F[b][j];return d;}
int share(int a,int b){int p=-1;for(int i=0;i<6;i++)if(F[a][i]&&F[a][i]==F[b][i]){if(p>=0)return -1;p=i;}return p;}
array<int,6> normparams(int a,int b){int c=share(a,b);assert(c>=0);int i=-1,j=-1;for(int k=0;k<6;k++)if(k!=c){if(F[a][k])i=k;if(F[b][k])j=k;}assert(i>=0&&j>=0&&i!=j);array<int,6>p={c,i,j,0,0,0};int t=3;for(int k=0;k<6;k++)if(k!=c&&k!=i&&k!=j)p[t++]=k;return p;}
int trans(int x,int a,int b,const array<int,6>&p){int y=0;for(int j=0;j<6;j++){int s=j<2?F[a][p[j]]:j==2?F[b][p[j]]:1;y=3*y+F[x][p[j]]*s%3;}return ix[y];}
U mask(const array<int,7>&A){U m=0;for(int x:A){assert(ix[x]>=0);m|=U(1)<<ix[x];}return m;}
int convert(int b,uint32_t p){int q=0;for(int i=0;i<7;i++)if(b>>i&1)q|=1<<((p>>(3*i))&7);return q;}
int main(){for(int x=0;x<729;x++){int q=x;for(int j=5;j>=0;j--)F[x][j]=q%3,q/=3;}fill(ix,ix+729,-1);int k=0;for(int x=0;x<729;x++){int d=0;for(int j=0;j<6;j++)d+=F[x][j]!=0;if(d==2)V[k]=x,ix[x]=k,k++;}assert(k==60);
 for(int s=0;s<2;s++){array<int,3>p={3,4,5};do{for(int m=0;m<8;m++){array<int,60>g;for(int i=0;i<60;i++){auto f=F[V[i]];int y=3*(3*f[0]+f[s?2:1])+f[s?1:2];for(int j:p)y=3*y+f[j]*((m>>(j-3)&1)?2:1)%3;g[i]=ix[y];assert(g[i]>=0);}stab.push_back(g);}}while(next_permutation(p.begin(),p.end()));}
 ifstream in("/tmp/a373-required-unmarked-stars.txt");array<int,7>A;while(in>>A[0]){for(int j=1;j<7;j++)in>>A[j];sort(A.begin(),A.end());sid[mask(A)]=stars.size();stars.push_back(A);}labelCanon.resize(stars.size());labelId.resize(stars.size());for(auto&q:labelId)q.fill(-1);
 for(int i=0;i<(int)stars.size();i++){auto&A=stars[i];U orig=mask(A);vector<uint32_t>autos;
  for(int a:A)for(int b:A)if(a!=b&&share(a,b)>=0){auto p=normparams(a,b);array<int,7>B;for(int j=0;j<7;j++)B[j]=trans(A[j],a,b,p);for(auto&g:stab){array<pair<int,int>,7>Q;for(int j=0;j<7;j++)Q[j]={g[B[j]],j};sort(Q.begin(),Q.end());U m=0;uint32_t v=0;for(int j=0;j<7;j++){m|=U(1)<<Q[j].first;v|=Q[j].second<<(3*j);}auto [it,added]=lookup.emplace(m,Map{i,v});assert(added||it->second.id==i);if(m==orig)autos.push_back(v);}}
  assert(!autos.empty());for(int b=0;b<128;b++){int q=127;for(uint32_t v:autos){int c=convert(b,v);q=min(q,min(c,127-c));}labelCanon[i][b]=q;}
 }
 assert(lookup.size()==459286);ifstream af("/tmp/a373-required-labeled-anchors.txt");int nA=0;array<int,8>B;while(af>>B[0]){for(int j=1;j<8;j++)af>>B[j];assert(B[0]==0);array<int,7>u;int c=0;for(int j=0;j<7;j++){u[j]=B[j+1]/3;if(B[j+1]%3==2)c|=1<<j;}assert(is_sorted(u.begin(),u.end()));int id=sid.at(mask(u)),q=labelCanon[id][c];assert(labelId[id][q]<0);labelId[id][q]=nA++;}assert(nA==4232);
 for(int x=0;x<2187;x++){int q=x;for(int j=6;j>=0;j--)W[x][j]=q%3,q/=3;for(int j=0;j<7;j++){int s=0;for(int k=0;k<7;k++)if(k!=j)s=3*s+W[x][k];P[x][j]=s;Z[x][j]=W[x][j];}}
 int n;cin>>n;vector<array<int,99>>C(n);for(auto&a:C)for(int&w:a)cin>>w;vector<int>counts(nA),sc(stars.size());long long tests=0,roots=0;auto st=chrono::steady_clock::now();
 for(int p=0;p<n;p++){for(int x:C[p])for(int j=0;j<7;j++){vector<pair<int,int>>N;
   for(int y:C[p])if(W[x][j]!=W[y][j]){int d=0;for(int z=0;z<7;z++)d+=W[x][z]!=W[y][z];if(d!=3)continue;int t=0;for(int z=0;z<7;z++)if(z!=j)t=3*t+(W[y][z]-W[x][z]+3)%3;assert(ix[t]>=0);N.emplace_back(t,(W[y][j]-W[x][j]+3)%3);}
   int sz=N.size();if(sz<7)continue;assert(sz<=12);roots++;
   for(int m=0;m<(1<<sz);m++)if(__builtin_popcount((unsigned)m)==7){vector<pair<int,int>>u;for(int i=0;i<sz;i++)if(m>>i&1)u.push_back(N[i]);int a=-1,b=-1;for(auto [x,c]:u){for(auto[y,e]:u)if(x!=y&&share(x,y)>=0){a=x;b=y;break;}if(a>=0)break;}assert(a>=0);auto p=normparams(a,b);for(auto&[x,c]:u)x=trans(x,a,b,p);sort(u.begin(),u.end());U q=0;int c=0;for(int i=0;i<7;i++){q|=U(1)<<u[i].first;if(u[i].second==2)c|=1<<i;}auto z=lookup.at(q);int f=labelCanon[z.id][convert(c,z.perm)],id=labelId[z.id][f];assert(id>=0);counts[id]++;sc[z.id]++;tests++;}
  }if((p+1)%25==0)cout<<"parents "<<p+1<<" roots "<<roots<<" anchors "<<tests<<" distinct labeled "<<count_if(counts.begin(),counts.end(),[](int x){return x>0;})<<" distinct stars "<<count_if(sc.begin(),sc.end(),[](int x){return x>0;})<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
 }
 ofstream out("/tmp/a373-required-anchor-census.txt");for(int i=0;i<nA;i++)out<<i<<" "<<counts[i]<<"\n";cout<<"END parents "<<n<<" roots "<<roots<<" anchors "<<tests<<" distinct labeled "<<count_if(counts.begin(),counts.end(),[](int x){return x>0;})<<" distinct stars "<<count_if(sc.begin(),sc.end(),[](int x){return x>0;})<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
