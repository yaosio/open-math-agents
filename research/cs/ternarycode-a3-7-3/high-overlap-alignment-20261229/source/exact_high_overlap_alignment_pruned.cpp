// Exact high-overlap ternary Hamming isometries between two 99-word codes.
// Prefix projection histogram intersection is an upper bound on final overlap.
// Every assignment of an unused B coordinate and 3-symbol permutation is considered.
#include<bits/stdc++.h>
using namespace std;int A[99][7],B[99][7],X[99],Y[99],mapB[7],mapP[7],base3[8]={1,3,9,27,81,243,729,2187};int T,mode,seconds,cap;int best=0;uint64_t cnt[8]={},cuts[8]={},evals=0,sol=0;bool stopped=false;auto start=chrono::steady_clock::now();
vector<array<int,3>>perm;set<array<int,99>>seen;ofstream out;int initial[99];
struct Opt{int a,b,p,ub;};
void dfs(int k,int ma,int mb,array<short,99>&idxA,array<short,99>&idxB,int parentBound){
 if(stopped)return;if((++cnt[k]&4095)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds){stopped=true;return;}
 if(k==7){
  array<int,99>q;int ov=0;for(int i=0;i<99;i++){int w=0;for(int a=0;a<7;a++)w=3*w+perm[mapP[a]][B[i][mapB[a]]];q[i]=w;}
  sort(q.begin(),q.end());for(int v:q)ov+=binary_search(initial,initial+99,v);
  assert(ov>=T);best=max(best,ov);
  if(ov<99&&seen.insert(q).second){sol++;for(int v:q)out<<v<<" ";out<<"\n";}
  if(sol>=uint64_t(cap))stopped=true;return;
 }
 // Refining an existing partition can only reduce intersection mass.
 // Prefix bins that have no existing intersection can never contribute.
 // Evaluate only live bins, largest first, and stop once loss exceeds budget.
 short pa[2187]={},pb[2187]={};for(int i=0;i<99;i++)pa[idxA[i]]++,pb[idxB[i]]++;
 vector<pair<int,int>>groups;int check=0;
 for(int j=0;j<base3[k];j++){int v=min(pa[j],pb[j]);if(v)groups.emplace_back(v,j),check+=v;}
 assert(check==parentBound);sort(groups.begin(),groups.end(),greater<pair<int,int>>());
 vector<Opt>chosen;int chosenA=-1;
 for(int a=0;a<7;a++)if(!(ma>>a&1)){
  short ha[2187]={};for(int i=0;i<99;i++)ha[3*idxA[i]+A[i][a]]++;
  vector<Opt>local;
  for(int b=0;b<7;b++)if(!(mb>>b&1)){
   short hb[2187]={};for(int i=0;i<99;i++)hb[3*idxB[i]+B[i][b]]++;
   for(int p=0;p<6;p++){
    int ub=parentBound;for(auto [old,j]:groups){int now=0;for(int t=0;t<3;t++)now+=min(ha[3*j+perm[p][t]],hb[3*j+t]);ub-=old-now;if(ub<T)break;}++evals;
    if(ub>=T)local.push_back({a,b,p,ub});else cuts[k]++;
   }
  }
  if(local.empty())return;
  if(chosenA<0||local.size()<chosen.size()){chosenA=a;chosen=move(local);}
  if(mode==0)break;
 }
 sort(chosen.begin(),chosen.end(),[](auto x,auto y){return x.ub>y.ub;});
 array<short,99>ia,ib;for(int i=0;i<99;i++)ia[i]=3*idxA[i]+A[i][chosenA];
 for(auto o:chosen){mapB[o.a]=o.b;mapP[o.a]=o.p;for(int i=0;i<99;i++)ib[i]=3*idxB[i]+perm[o.p][B[i][o.b]];dfs(k+1,ma|(1<<o.a),mb|(1<<o.b),ia,ib,o.ub);if(stopped)break;}
}
int main(int ac,char**av){T=atoi(av[1]);mode=atoi(av[2]);seconds=atoi(av[3]);cap=atoi(av[4]);out.open(av[5]);array<int,3>p{0,1,2};do{perm.push_back(p);}while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<99;i++){int w;cin>>w;initial[i]=w;for(int j=6;j>=0;j--)A[i][j]=w%3,w/=3;}
 for(int i=0;i<99;i++){int w;cin>>w;for(int j=6;j>=0;j--)B[i][j]=w%3,w/=3;}
 sort(initial,initial+99);array<short,99>ia{},ib{};dfs(0,0,0,ia,ib,99);
 cout<<"status "<<(stopped?"CAP":"COMPLETE")<<" threshold "<<T<<" mode "<<mode<<" aligned "<<sol<<" maxov "<<best<<" evals "<<evals<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" nodes";for(auto x:cnt)cout<<" "<<x;cout<<" cuts";for(auto x:cuts)cout<<" "<<x;cout<<"\n";
}
