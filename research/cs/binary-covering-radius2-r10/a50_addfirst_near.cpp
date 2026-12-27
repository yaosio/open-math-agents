#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int A[50],r[1024],h[1024],maskv[1024],N=1024,H,full;bool inA[1024];
U endpoints[1024];vector<int>C;int miss[30],id;long long pp,qq,tests,protpass,dp;int bestremaining;vector<int>addv,bestv;int maxk;bool found;int globalnear=1024;
int bit(int x){return h[x]<0?0:1<<h[x];}
bool check(const vector<int>&B){
 tests++;int k=B.size(),R[1024];copy(r,r+1024,R);U ep[1024];copy(endpoints,endpoints+1024,ep);
 for(int i=0;i<k;i++){for(int j=0;j<50;j++){int d=B[i]^A[j];R[d]++;ep[d]|=1ULL<<j;}for(int j=0;j<i;j++)R[B[i]^B[j]]++;}
 U protect=0;for(int d=1;d<1024;d++){if(!R[d])return false;if(R[d]==1)protect|=ep[d];}
 U free=((1ULL<<50)-1)^protect;int n=__builtin_popcountll(free);bestremaining=max(bestremaining,n);
 if(n>=k-1){
  // Minimize the missing syndromes of a 50-point subset by deleting k-1
  // unprotected old points, then optimally choosing the final old deletion.
  vector<int>rm0;bool got=false;
  function<void(U,int)> near=[&](U l,int q){if(got)return;if(!q){
    int holes=0;for(int d=1;d<1024;d++)holes+=!R[d];if(holes>=globalnear)return;
    for(int i=0;i<50;i++)if(find(rm0.begin(),rm0.end(),i)==rm0.end()){
     int loss=0;for(int j=0;j<50;j++)if(i!=j&&find(rm0.begin(),rm0.end(),j)==rm0.end())loss+=R[A[i]^A[j]]==1;
     for(int b:B)loss+=R[A[i]^b]==1;
     if(holes+loss<globalnear){globalnear=holes+loss;cout<<"NEAR "<<globalnear<<" id "<<id<<" ";for(int j=0;j<50;j++)if(i!=j&&find(rm0.begin(),rm0.end(),j)==rm0.end())cout<<A[j]<<" ";for(int b:B)cout<<b<<" ";cout<<endl;
       if(!globalnear){got=true;return;}
     }
    }return;}
   while(__builtin_popcountll(l)>=q){int i=__builtin_ctzll(l);l&=l-1;
    for(int j=0;j<50;j++)if(j!=i&&find(rm0.begin(),rm0.end(),j)==rm0.end())R[A[i]^A[j]]--;
    for(int b:B)R[A[i]^b]--;rm0.push_back(i);near(l,q-1);rm0.pop_back();
    for(int j=0;j<50;j++)if(j!=i&&find(rm0.begin(),rm0.end(),j)==rm0.end())R[A[i]^A[j]]++;
    for(int b:B)R[A[i]^b]++;
   }
  };near(free,k-1);if(got)return true;
 }
 if(n<k)return false;protpass++;
 vector<int>rm;bool success=false;
 function<void(U,int)> dfs=[&](U left,int l){if(success)return;if(!l){success=true;return;}
 while(__builtin_popcountll(left)>=l){int i=__builtin_ctzll(left);left&=left-1;int a=A[i]; bool ok=true;
 for(int j=0;j<50;j++)if(j!=i&&find(rm.begin(),rm.end(),j)==rm.end()){int d=a^A[j];if(--R[d]==0)ok=false;}
 for(int b:B)if(--R[a^b]==0)ok=false;
 if(ok){rm.push_back(i);dfs(left,l-1);if(success)return;rm.pop_back();}
 for(int j=0;j<50;j++)if(j!=i&&find(rm.begin(),rm.end(),j)==rm.end())R[a^A[j]]++;
 for(int b:B)R[a^b]++;
 }};
 dfs(free,k);
 if(success){cout<<"WITNESS "<<id<<" ";for(int i=0;i<50;i++)if(find(rm.begin(),rm.end(),i)==rm.end())cout<<A[i]<<" ";for(int b:B)cout<<b<<" ";cout<<endl;}return success;
}
int main(int argc,char**argv){maxk=atoi(argv[1]);int limit=atoi(argv[2]);id=0;while(id<limit&&cin>>A[0]){
 for(int i=1;i<50;i++)cin>>A[i];id++;fill(r,r+1024,0);fill(inA,inA+1024,false);fill(endpoints,endpoints+1024,0);for(int i=0;i<50;i++){inA[A[i]]=true;for(int j=0;j<i;j++){int d=A[i]^A[j];r[d]++;endpoints[d]=(1ULL<<i)|(1ULL<<j);}}
 fill(h,h+1024,-1);H=0;for(int d=1;d<1024;d++)if(!r[d]){h[d]=H;miss[H++]=d;}
 if(H>20){cerr<<"too many holes\n";continue;}full=(1<<H)-1;C.clear();for(int p=0;p<1024;p++)if(!inA[p]){C.push_back(p);int m=0;for(int x:A)m|=bit(p^x);maskv[p]=m;}
 // The target syndrome set is tiny. For a third point, precompute all candidates
 // whose new-old coverage includes a specified mask (superset table).
 vector<vector<int>>covers(1<<H);
 if(maxk>=3)for(int p:C)for(int x=maskv[p];;x=(x-1)&maskv[p]){covers[x].push_back(p);if(!x)break;}
 pp=qq=tests=protpass=dp=0;bestremaining=0;found=false;
 for(int p:C)if(maskv[p]==full&&check({p})){found=true;break;}
 if(maxk>=2&&!found)for(int p:C)for(int q:C)if(p<q){pp++;int m=maskv[p]|maskv[q]|bit(p^q);if(m==full&&check({p,q})){found=true;goto done;}
 if(maxk>=3){int missing=full^m;
 // A third point r must cover all missing except at most two via its differences
 // with p and q. If there is such a mutual difference, r is uniquely determined
 // by that direction and one of the two first points.
 for(int v:covers[missing])if(v>q){qq++;if(check({p,q,v})){found=true;goto done;}}
 int choices[64],n=0;for(int b=missing;b;b&=b-1){int d=miss[__builtin_ctz(b)];for(int v:{p^d,q^d})if(v>q&&!inA[v]&&find(choices,choices+n,v)==choices+n)choices[n++]=v;}
 for(int k=0;k<n;k++){int v=choices[k];if((maskv[v]|bit(p^v)|bit(q^v)|m)==full&&(maskv[v]&missing)!=missing){qq++;if(check({p,q,v})){found=true;goto done;}}}
 }}
 done:cerr<<"id "<<id<<" holes "<<H<<" pair "<<pp<<" triplecover "<<qq<<" fullcover "<<tests<<" protectedpass "<<protpass<<" maxremovable "<<bestremaining<<" found "<<found<<endl;
 if(found)return 0;
 }}
