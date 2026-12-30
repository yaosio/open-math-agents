// Exact root-profile matching for 34 sections with one or two five-cells,
// all other pair cells 3/4. Hash collisions only introduce candidates;
// the literal core is checked after every complete isometry.
#include<bits/stdc++.h>
using namespace std;using P=array<array<uint32_t,3>,5>;using Mark=array<int,6>;using Row=array<int,7>;using Sig=array<int,7>;
int W[729][6],V[243][5],D[243][243],pow3[5]={81,27,9,3,1};
struct Ori{int id,kind;vector<int>C,E;bitset<243>B,F;vector<Mark>M;};vector<Ori> O;
P profile(const vector<int>&C,int r){P p{};for(int x:C){uint32_t b=1u<<(5*D[x][r]);for(int j=0;j<5;j++)p[j][V[x][j]]+=b;}return p;}
uint64_t key(P p,int r){for(int j=0;j<5;j++){swap(p[j][0],p[j][V[r][j]]);if(p[j][1]>p[j][2])swap(p[j][1],p[j][2]);}sort(p.begin(),p.end());uint64_t h=1469598103934665603ull;for(auto &a:p)for(auto x:a){h^=x;h*=1099511628211ull;}return h;}
int proj(int w,int i){int z=0;for(int j=0;j<6;j++)if(j!=i)z=3*z+W[w][j];return z;}
Sig signature(vector<Row>A,vector<Row>B){Sig best;best.fill(INT_MAX);for(int aa=0;aa<(A.size()>=2?2:1);aa++){for(int bb=0;bb<(B.size()>=2?2:1);bb++){
 vector<Row> R=A;R.insert(R.end(),B.begin(),B.end());Sig s{};for(int j=0;j<7;j++){int lab[3]={0,0,0},n=0,x=0;for(auto &r:R){int v=r[j],y=0;if(v>=0){if(!lab[v])lab[v]=++n;y=lab[v];}x=5*x+y;}s[j]=x;}sort(s.begin()+2,s.end());best=min(best,s);if(B.size()>=2)swap(B[0],B[1]);}if(A.size()>=2)swap(A[0],A[1]);}return best;}
int main(int ac,char**av){
 for(int i=0;i<729;i++){int z=i;for(int j=5;j>=0;j--)W[i][j]=z%3,z/=3;}
 for(int i=0;i<243;i++){int z=i;for(int j=4;j>=0;j--)V[i][j]=z%3,z/=3;}
 for(int i=0;i<243;i++)for(int j=0;j<243;j++)for(int h=0;h<5;h++)D[i][j]+=V[i][h]!=V[j][h];
 int id=0,nkind[4]{};for(int kind=1;kind<=3;kind++){ifstream f(av[kind]);string l;while(getline(f,l)){if(l.empty())continue;istringstream s(l);vector<int>A;int x;while(s>>x)A.push_back(x);assert(A.size()==34&&set<int>(A.begin(),A.end()).size()==34);for(int a:A)for(int b:A)if(a!=b){int d=0;for(int j=0;j<6;j++)d+=W[a][j]!=W[b][j];assert(d>=3);}
 vector<Mark> M,L;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){int c[9]{};for(int w:A)c[3*W[w][i]+W[w][j]]++;for(int a=0;a<9;a++){assert(c[a]>=2&&c[a]<=5);if(c[a]==5||c[a]==2){Mark m;m.fill(-1);m[i]=a/3;m[j]=a%3;(c[a]==5?M:L).push_back(m);}}}assert(M.size()==min(kind,2)&&L.size()==(kind==3));M.insert(M.end(),L.begin(),L.end());
 for(int i=0;i<6;i++)for(int a=0;a<3;a++){Ori o;o.id=id;o.kind=kind;for(int w:A){int x=proj(w,i);if(W[w][i]==a)o.C.push_back(x),o.B[x]=1;else o.E.push_back(x),o.F[x]=1;}sort(o.C.begin(),o.C.end());for(auto m:M){Mark q;q.fill(-1);for(int j=0;j<6;j++)if(m[j]>=0){if(j==i)q[5]=(m[j]-a+3)%3;else q[j-(j>i)]=m[j];}o.M.push_back(q);}O.push_back(move(o));}id++;nkind[kind]++;}}
 cerr<<"types "<<nkind[1]<<" "<<nkind[2]<<" "<<nkind[3]<<" orientations "<<O.size()<<endl;
 // Independent direct rooted monomial-hash replay, no root-profile pruning.
 uint64_t H[243],seed=0x5a17ab9483c109feull;for(auto &h:H){seed+=0x9e3779b97f4a7c15ull;uint64_t z=seed;z=(z^(z>>30))*0xbf58476d1ce4e5b9ull;z=(z^(z>>27))*0x94d049bb133111ebull;h=z^(z>>31);}
 static uint8_t sub[243][243],add[243][243];
 for(int r=0;r<243;r++)for(int w=0;w<243;w++){int x=0,y=0;for(int j=0;j<5;j++){x=3*x+(V[w][j]-V[r][j]+3)%3;y=3*y+(V[w][j]+V[r][j])%3;}sub[r][w]=x;add[r][w]=y;}
 struct GM{array<int,5>p,z;array<uint8_t,243>v;};vector<GM>G;
 array<int,5>p{0,1,2,3,4};do{for(int m=0;m<32;m++){GM g;g.p=p;for(int j=0;j<5;j++)g.z[j]=1+(m>>j&1);for(int w=0;w<243;w++){int x=0;for(int j=0;j<5;j++)x=3*x+V[w][p[j]]*g.z[j]%3;g.v[w]=x;}G.push_back(g);}}while(next_permutation(p.begin(),p.end()));assert(G.size()==3840);
 struct Entry{int oi,r;};unordered_map<uint64_t,vector<Entry>>index;long long nr=0;
 for(int i=0;i<(int)O.size();i++)for(int r:O[i].C){uint64_t h=0;for(int w:O[i].C)h^=H[sub[r][w]];index[h].push_back({i,r});nr++;}
 cerr<<"root entries "<<nr<<" keys "<<index.size()<<endl;
 map<tuple<int,int,Sig>,long long>E;long long align[4][4]{},good[4][4]{};
 for(int i=0;i<(int)O.size();i++){auto &A=O[i];int r=A.C[0];vector<uint8_t>C,F;for(int w:A.C)C.push_back(sub[r][w]);for(int w:A.E)F.push_back(sub[r][w]);
 for(auto &g:G){uint64_t h=0;for(int w:C)h^=H[g.v[w]];auto it=index.find(h);if(it==index.end())continue;
 for(auto [j,s]:it->second){auto &B=O[j];if(A.kind<3&&B.kind<3)continue;if(A.C.size()!=B.C.size())continue;
 bool ok=true;for(int w:C)if(!B.B[add[s][g.v[w]]]){ok=false;break;}if(!ok)continue;align[A.kind][B.kind]++;for(int w:F)if(B.F[add[s][g.v[w]]]){ok=false;break;}if(!ok)continue;good[A.kind][B.kind]++;
 vector<Row>MA,MB;for(auto q:A.M){Row R;R.fill(-1);R[0]=0;if(q[5]>=0)R[1]=q[5];for(int k=0;k<5;k++){int j=g.p[k];if(q[j]>=0)R[2+k]=(g.z[k]*(q[j]-V[r][j]+3)+V[s][k])%3;}MA.push_back(R);}for(auto q:B.M){Row R;R.fill(-1);R[1]=0;if(q[5]>=0)R[0]=q[5];for(int k=0;k<5;k++)if(q[k]>=0)R[2+k]=q[k];MB.push_back(R);}E[{A.id,B.id,signature(MA,MB)}]++;
 }}
 if((i+1)%10000==0)cerr<<"processed "<<i+1<<" / "<<O.size()<<endl;}
 for(int a=1;a<=3;a++)for(int b=1;b<=3;b++)cout<<"counts "<<a<<" "<<b<<" "<<align[a][b]<<" "<<good[a][b]<<"\n";
 for(auto &[k,n]:E){auto [i,j,s]=k;cout<<"edge "<<i<<" "<<j;for(int z:s)cout<<" "<<z;cout<<" "<<n<<"\n";}
}
