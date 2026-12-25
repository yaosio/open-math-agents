#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Pat{U mask,val;int last;};
int m;uint64_t prefix_count=0,root_cut=0,nodes=0,branch_cut=0,live_witnesses=0,raw=0,unique_pat=0;string w;vector<vector<Pat>> pats;
bool sf_append(){int n=w.size();for(int l=1;2*l<=n;l++)if(w.compare(n-2*l,l,w,n-l,l)==0)return false;return true;}
void build(){
 pats.assign(4*(m+1),{});
 for(int g=0;g<=m;g++)for(int l=2;l<=m+1;l++)for(int A=max(0,l-1-(m-g));A<=min(l-1,g);A++){int B=l-1-A;
  for(int c=0;c<4;c++){if((g&&w[g-1]=='0'+c)||w[g]=='0'+c)continue;U mask=0,val=0;int last=-1;bool ok=true;
   auto add=[&](int p,int x){if(p<=m){if(w[p]!='0'+x)ok=false;}else{int i=p-m-1;if(i>=31)abort();U b=3ULL<<(2*i),v=(U)x<<(2*i);if((mask&b)&&((val&b)!=v))ok=false;mask|=b;val|=v;last=max(last,i);}};
   add(g+l-1,c);for(int j=g-A;j<g;j++)add(j+l-1,w[j]-'0');for(int j=g;j<g+B;j++)add(j+l,w[j]-'0');
   if(ok){raw++;pats[g*4+c].push_back({mask,val,last});}
  }
 }
 for(auto &v:pats){sort(v.begin(),v.end(),[](Pat a,Pat b){int x=__builtin_popcountll(a.mask),y=__builtin_popcountll(b.mask);return tie(x,a.mask,a.val)<tie(y,b.mask,b.val);});vector<Pat>t;
  for(auto p:v){bool covered=false;for(auto q:t)if((p.mask&q.mask)==q.mask&&(p.val&q.mask)==q.val){covered=true;break;}if(!covered)t.push_back(p);}
  v=move(t);unique_pat+=v.size();
 }
}
long long checked=0; bool checkmax(){int n=w.size(),ct=0;for(int g=0;g<=m&&g<n;g++){unsigned mask=0,adj=0;if(g)adj|=1u<<(w[g-1]-'0');adj|=1u<<(w[g]-'0');for(int l=2;l<=m+1&&g+l<=n&&2*l<=n+1;l++){int L=0,R=0;while(g-L>0&&w[g-L-1]==w[g-L+l-2])L++;while(g+R+l<n&&w[g+R]==w[g+R+l])R++;if(L+R>=l-1&&g+R<=m)mask|=1u<<(w[g+l-1]-'0');}ct+=__builtin_popcount(mask&~adj);}checked++;if(ct>m){cout<<"MAXIMAL ALL PERIOD HALL FAIL m="<<m<<" count="<<ct<<" word="<<w<<endl;return false;}return true;}
bool dfs_suffix(U mask,U val,int depth){
 nodes++;int possible=0,certain=0;
 for(auto&v:pats){bool p=false,c=false;for(auto q:v)if(((q.val^val)&q.mask&mask)==0){p=true;if((q.mask&mask)==q.mask){c=true;break;}}possible+=p;certain+=c;}
 if(certain>m&&!checkmax())return false;
 if(possible<=m){branch_cut++;return true;}if(depth>=m+1)return true;
 for(char c='0';c<='3';c++){w+=c;if(sf_append()&&!dfs_suffix(mask|(3ULL<<(2*depth)),val|((U)(c-'0')<<(2*depth)),depth+1))return false;w.pop_back();}
 return true;
}
bool prefixes(int k){if((int)w.size()==m+1){prefix_count++;build();int poss=0;for(auto&v:pats)poss+=!v.empty();if(poss<=m){root_cut++;return true;}return dfs_suffix(0,0,0);}
 for(int c=0;c<min(4,k+1);c++){w+='0'+c;if(sf_append()&&!prefixes(max(k,c+1)))return false;w.pop_back();}return true;}
int main(int argc,char**argv){m=atoi(argv[1]);auto t=chrono::steady_clock::now();bool ok=prefixes(0);cout<<"m "<<m<<" result "<<ok<<" prefixes "<<prefix_count<<" root_pruned "<<root_cut<<" suffix_nodes "<<nodes<<" suffix_pruned "<<branch_cut<<" raw_patterns "<<raw<<" unique_patterns "<<unique_pat<<" exact_max_checks "<<checked<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return !ok;}
