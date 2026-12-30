// Exact Hamming-isometry orbits of up to four unordered points.
// Enumerate column equality partitions (<=3 blocks) and all multisets
// of seven columns. Canonicalize over permutations of the row labels.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using W=array<int,7>;using R=vector<W>;
vector<array<int,4>> pat[5]; vector<vector<int>> pm[5];unordered_map<int,int> pi[5];
unordered_map<U,int> ids[5];vector<R> reps;vector<array<int,16>> subset;
// encode restricted-growth partition
int code(array<int,4>a,int k){int m[4]={-1,-1,-1,-1},n=0,z=0;for(int i=0;i<k;i++){if(m[a[i]]<0)m[a[i]]=n++;z=4*z+m[a[i]];}return z;}
void genpat(int k,int i,int mc,array<int,4>a){if(i==k){pi[k][code(a,k)]=pat[k].size();pat[k].push_back(a);return;}for(int j=0;j<=min(2,mc+1);j++){a[i]=j;genpat(k,i+1,max(mc,j),a);}}
U key(const R&A){int k=A.size();U z=0;for(int j=0;j<7;j++){array<int,4>a{};for(int i=0;i<k;i++)a[i]=A[i][j];z+=U(1)<<(3*pi[k].at(code(a,k)));}return z;}
int index(R A){sort(A.begin(),A.end());A.erase(unique(A.begin(),A.end()),A.end());if(A.empty())return 0;return ids[A.size()].at(key(A));}
int hd(W a,W b){int n=0;for(int i=0;i<7;i++)n+=a[i]!=b[i];return n;}
void tour(int k,int left,int pos,vector<int>&c){if(!left){R a(k);int j=0;U raw=0;for(int i=0;i<(int)c.size();i++){raw+=U(c[i])<<(3*i);for(int t=0;t<c[i];t++,j++)for(int v=0;v<k;v++)a[v][j]=pat[k][i][v];}
 if(ids[k].count(raw))return;
 bool valid=true,distinct=true;for(int x=0;x<k;x++)for(int y=0;y<x;y++){int d=hd(a[x],a[y]);valid&=d>=3;distinct&=d>0;}
 if(!distinct)return;
 int id=valid?(int)reps.size():-1;if(valid)reps.push_back(a);
 // All row-order permutations give the same isometry orbit.
 vector<int> p(k);iota(p.begin(),p.end(),0);
 do{R b(k);for(int i=0;i<k;i++)b[i]=a[p[i]];U v=key(b);auto it=ids[k].find(v);assert(it==ids[k].end()||it->second==id);ids[k][v]=id;}while(next_permutation(p.begin(),p.end()));
 // Record even invalid distinct representatives for atomic consistency.
 array<int,16> sub{};for(int m=0;m<(1<<k);m++){if(m==(1<<k)-1)sub[m]=id;else{R b;for(int i=0;i<k;i++)if(m>>i&1)b.push_back(a[i]);sub[m]=index(b);}}
 subset.push_back(sub); cout<<"A "<<k;for(int m=0;m<(1<<k);m++)cout<<" "<<sub[m];cout<<"\n";return;}
 if(pos==(int)c.size())return;for(int i=0;i<=left;i++){c[pos]=i;tour(k,left-i,pos+1,c);}c[pos]=0;}
int main(int argc,char**argv){reps.push_back({});for(int k=1;k<=4;k++){genpat(k,0,-1,{});vector<int>c(pat[k].size());tour(k,7,0,c);cerr<<"k "<<k<<" partitions "<<pat[k].size()<<" raw distinct "<<ids[k].size()<<" valid cumulative "<<reps.size()<<" atomic orbits "<<subset.size()<<"\n";}
 if(argc>=3){
  // Selected pair conditioned PSD matrix, both fixed anchors retained.
  int d=stoi(argv[2]);
  if(d==0){
   vector<W> V;W z{};for(int n=0;n<2187;n++){W w{};int q=n;for(int j=6;j>=0;j--)w[j]=q%3,q/=3;V.push_back(w);}
   int n=V.size();ofstream g(argv[1],ios::binary);U sh[7][3][3];for(int j=0;j<7;j++)for(int x=0;x<3;x++)for(int y=0;y<3;y++)sh[j][x][y]=U(1)<<(3*pi[3].at(code({0,x,y,0},3)));
   vector<uint16_t> M(size_t(n)*n);for(int x=0;x<n;x++)for(int y=0;y<=x;y++){
    int id;if(x==y||x==0||y==0)id=index({z,V[x],V[y]});
    else{U u=0;for(int j=0;j<7;j++)u+=sh[j][V[x][j]][V[y][j]];id=ids[3].at(u);}
    if((x*739+y)%127==0)assert(id==index({z,V[x],V[y]}));
    M[size_t(x)*n+y]=M[size_t(y)*n+x]=id<0?65535:id;
   }g.write((char*)M.data(),M.size()*2);return 0;
  }
  assert(d>=3&&d<=7);W z{},p{};for(int j=0;j<d;j++)p[j]=1;
  vector<W> V;vector<int> names;for(int n=0;n<2187;n++){W w{};int q=n;for(int j=6;j>=0;j--)w[j]=q%3,q/=3;if((w==z||hd(w,z)>=3)&&(w==p||hd(w,p)>=3)){V.push_back(w);names.push_back(n);}}
  int n=V.size();ofstream g(argv[1],ios::binary);int anchor=index({z,p});g.write((char*)&n,4);g.write((char*)&anchor,4);g.write((char*)names.data(),4*n);
  U sh[7][3][3];for(int j=0;j<7;j++)for(int x=0;x<3;x++)for(int y=0;y<3;y++)sh[j][x][y]=U(1)<<(3*pi[4].at(code({z[j],p[j],x,y},4)));
  vector<uint16_t>M(size_t(n)*n);for(int x=0;x<n;x++)for(int y=0;y<=x;y++){int id;
   if(x==y||V[x]==z||V[x]==p||V[y]==z||V[y]==p)id=index({z,p,V[x],V[y]});
   else{U u=0;for(int j=0;j<7;j++)u+=sh[j][V[x][j]][V[y][j]];id=ids[4].at(u);}
   // Check direct index on deterministic sample.
   if((x*739+y)%127==0)assert(id==index({z,p,V[x],V[y]}));
   M[size_t(x)*n+y]=M[size_t(y)*n+x]=id<0?65535:id;
  }g.write((char*)M.data(),M.size()*2);cerr<<"pair distance "<<d<<" active "<<n<<" id "<<anchor<<"\n";return 0;
 }
 ofstream f(argv[1],ios::binary);int nv=reps.size();f.write((char*)&nv,4);
 int ct=0;for(auto&A:reps)ct+=A.size()<=3;f.write((char*)&ct,4);
 for(int id=0;id<nv;id++){auto A=reps[id];int k=A.size();if(k>3)continue;f.write((char*)&id,4);f.write((char*)&k,4);for(auto w:A)f.write((char*)w.data(),28);
  for(int m=0;m<(1<<k);m++){R b;for(int i=0;i<k;i++)if(m>>i&1)b.push_back(A[i]);int v=index(b);f.write((char*)&v,4);
   for(int y=0;y<2187;y++){W w{};int q=y;for(int j=6;j>=0;j--)w[j]=q%3,q/=3;auto c=b;c.push_back(w);int z=index(c);f.write((char*)&z,4);}}
 }
}
