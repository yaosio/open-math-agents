#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int A[50],r[1024],needid[1024],k,anchor;bool inA[1024];U ep[1024],full;vector<int> pts,score,added;vector<U> masks;long long nodes,passed,prot,limit=3000000;bool cap,yes;
int rot(int x){int y=x&15;for(int i=0;i<3;i++){int z=x>>(4+2*i)&3;y|=(z==0?0:z==1?2:z==2?3:1)<<(4+2*i);}return y;}
inline U bit(int d){return needid[d]<0?0:1ULL<<needid[d];}
bool check(){
 passed++;int R[1024];U E[1024];copy(r,r+1024,R);copy(ep,ep+1024,E);
 for(int i=0;i<k;i++){for(int j=0;j<50;j++){int d=added[i]^A[j];R[d]++;E[d]|=1ULL<<j;}for(int j=0;j<i;j++)R[added[i]^added[j]]++;}
 U protect=0;for(int d=1;d<1024;d++){if(!R[d])return false;if(R[d]==1)protect|=E[d];}
 U free=((1ULL<<50)-1)^protect;if(!(free>>anchor&1)||__builtin_popcountll(free)<k)return false;prot++;
 auto remove=[&](int i,U gone,int delta){bool ok=true;for(int j=0;j<50;j++)if(i!=j&&!(gone>>j&1)){int d=A[i]^A[j];R[d]+=delta;if(!R[d])ok=false;}for(int p:added){R[p^A[i]]+=delta;if(!R[p^A[i]])ok=false;}return ok;};
 if(!remove(anchor,0,-1))return false;U removed=0;
 function<bool(U,int,U)> dfs=[&](U cand,int left,U gone){
  if(!left){removed=gone;return true;}
  while(__builtin_popcountll(cand)>=left){int i=__builtin_ctzll(cand);cand&=cand-1;bool ok=remove(i,gone,-1);if(ok&&dfs(cand,left-1,gone|(1ULL<<i)))return true;remove(i,gone,1);}return false;
 };
 if(dfs(free&~(1ULL<<anchor),k-1,1ULL<<anchor)){cout<<"WITNESS";for(int i=0;i<50;i++)if(!(removed>>i&1))cout<<" "<<A[i];for(int p:added)cout<<" "<<p;cout<<endl;return true;}return false;
}
void dfs(int start,int left,U covered){
 if(++nodes>limit){cap=true;return;}
 if(!left){if(covered==full&&check())yes=true;return;}
 int missing=__builtin_popcountll(full&~covered),dep=added.size();
 // At most left*dep + C(left,2) new-new contributions.
 int future=left*dep+left*(left-1)/2;
 for(int j=start;j+left<=(int)pts.size();j++){
  int bound=future;for(int d=0;d<left;d++)bound+=score[j+d];
  if(bound<missing)break;
  U m=masks[j];for(int p:added)m|=bit(p^pts[j]);U next=covered|m;
  if(left==1&&next!=full)continue;
  if(left>1){
   int remaining=__builtin_popcountll(full&~next);
   int top= (left-1)*(dep+1)+(left-1)*(left-2)/2;
   for(int d=1;d<left;d++)top+=score[j+d];
   if(top<remaining)continue;
  }
  added.push_back(pts[j]);dfs(j+1,left-1,next);added.pop_back();if(cap||yes)return;
 }
}
int main(int argc,char**argv){k=atoi(argv[1]);if(argc>2)limit=stoll(argv[2]);for(int &a:A)cin>>a;for(int i=0;i<50;i++){inA[A[i]]=1;for(int j=0;j<i;j++){int d=A[i]^A[j];r[d]++;ep[d]=(1ULL<<i)|(1ULL<<j);}}
 int closed=0,caps=0;
 for(anchor=0;anchor<50;anchor++){
  if(A[anchor]>min(rot(A[anchor]),rot(rot(A[anchor]))))continue;
  fill(needid,needid+1024,-1);int h=0;for(int d=1;d<1024;d++)if(r[d]==0||(r[d]==1&&(ep[d]>>anchor&1)))needid[d]=h++;
  full=(1ULL<<h)-1;vector<pair<int,int>> cand;U tmp[1024]={};
  for(int p=0;p<1024;p++)if(!inA[p]){for(int a:A)tmp[p]|=bit(p^a);cand.emplace_back(-__builtin_popcountll(tmp[p]),p);}
  sort(cand.begin(),cand.end());pts.clear();score.clear();masks.clear();
  for(auto [s,p]:cand){pts.push_back(p);score.push_back(-s);masks.push_back(tmp[p]);}
  nodes=passed=prot=0;cap=yes=false;added.clear();dfs(0,k,0);
  cout<<"k "<<k<<" anchor "<<A[anchor]<<" demand "<<h<<" nodes "<<nodes<<" anchorcovers "<<passed<<" protectedpasses "<<prot<<" "<<(yes?"YES":cap?"CAP":"NO")<<endl;
  if(yes)return 0;closed+=!cap;caps+=cap;
 }
 cout<<"SUMMARY "<<k<<" closed "<<closed<<" caps "<<caps<<endl;
}
