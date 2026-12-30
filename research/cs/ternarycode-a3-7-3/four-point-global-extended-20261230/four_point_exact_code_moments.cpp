// Exact Hamming-isometry orbits of up to four unordered points.
// Enumerate column equality partitions (<=3 blocks) and all multisets
// of seven columns. Canonicalize over permutations of the row labels.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using W=array<int,7>;using R=vector<W>;
vector<array<int,4>> pat[5]; vector<vector<int>> pm[5];unordered_map<int,int> pi[5];
unordered_map<U,int> ids[5];vector<R> reps;vector<uint64_t> ambient;vector<array<int,16>> subset;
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
 int id=valid?(int)reps.size():-1;if(valid){reps.push_back(a);ambient.push_back(0);}
 // All row-order permutations give the same isometry orbit.
 vector<int> p(k);iota(p.begin(),p.end(),0);set<U> unique;
 do{R b(k);for(int i=0;i<k;i++)b[i]=a[p[i]];U v=key(b);unique.insert(v);auto it=ids[k].find(v);assert(it==ids[k].end()||it->second==id);ids[k][v]=id;}while(next_permutation(p.begin(),p.end()));
 if(valid){
 uint64_t w=5040;for(int t:c){for(int j=2;j<=t;j++)w/=j;}
 // Division by each factorial is exact cumulatively because multinomial.
 for(int i=0;i<(int)c.size();i++){
  int blocks=1+*max_element(pat[k][i].begin(),pat[k][i].begin()+k);
  uint64_t factor=blocks==1?3:6;for(int j=0;j<c[i];j++)w*=factor;
 }
 uint64_t f=1;for(int j=2;j<=k;j++)f*=j;
 assert((w*unique.size())%f==0);ambient[id]=w*unique.size()/f;
 }
 // Record even invalid distinct representatives for atomic consistency.
 array<int,16> sub{};for(int m=0;m<(1<<k);m++){if(m==(1<<k)-1)sub[m]=id;else{R b;for(int i=0;i<k;i++)if(m>>i&1)b.push_back(a[i]);sub[m]=index(b);}}
 subset.push_back(sub); return;}
 if(pos==(int)c.size())return;for(int i=0;i<=left;i++){c[pos]=i;tour(k,left-i,pos+1,c);}c[pos]=0;}
int main(int argc,char**argv){
 reps.push_back({});ambient.push_back(1);
 for(int k=1;k<=4;k++){genpat(k,0,-1,{});vector<int>c(pat[k].size());tour(k,7,0,c);}
 int M;cin>>M;R A(M);for(auto&w:A){int n;cin>>n;for(int j=6;j>=0;j--)w[j]=n%3,n/=3;}
 sort(A.begin(),A.end());for(int i=0;i<M;i++)for(int j=0;j<i;j++)assert(hd(A[i],A[j])>=3);
 vector<uint64_t> count(reps.size());count[0]=1;
 function<void(int,int,R&)> dfs=[&](int start,int left,R&T){if(!left){int id=index(T);assert(id>=0);count[id]++;return;}
 for(int i=start;i+left<=M;i++){T.push_back(A[i]);dfs(i+1,left-1,T);T.pop_back();}};
 for(int k=1;k<=4;k++){R T;dfs(0,k,T);}
 uint64_t total[5]={},ct[5]={};for(int i=0;i<(int)reps.size();i++){int k=reps[i].size();total[k]+=ambient[i];ct[k]+=count[i];cout<<i<<" "<<k<<" "<<count[i]<<" "<<ambient[i]<<"\n";}
 for(int k=0;k<=4;k++)cerr<<"k "<<k<<" code tuples "<<ct[k]<<" ambient valid tuples "<<total[k]<<"\n";
}
