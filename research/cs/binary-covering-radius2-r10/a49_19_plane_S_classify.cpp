#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;using W=__uint128_t;
struct Shape {vector<int>S;array<int,128>col;vector<int>sig;W cent=0;long long count=0;};
Shape make(const vector<int>&S){
 Shape A;A.S=S;int p[128]={},t[128]={};bool m[128]={};for(int x:S)m[x]=1;
 for(int i=0;i<15;i++)for(int j=0;j<i;j++){p[S[i]^S[j]]++;for(int k=0;k<j;k++)t[S[i]^S[j]^S[k]]++;}
 for(int x=0;x<128;x++)A.col[x]=int(m[x])+2*p[x]+32*t[x];
 A.col[0]+=10000000;A.sig.assign(A.col.begin(),A.col.end());sort(A.sig.begin(),A.sig.end());
 return A;
}
int mapF[128],sA[128],sB[128];bool inA[128],inB[128];long long eqnodes=0;
bool extend(const Shape&A,const Shape&B,int n){
 eqnodes++;if(n==128){for(int i=0;i<128;i++)mapF[sA[i]]=sB[i];return true;}
 int x=-1,best=999;
 // choose the source whose first color is least frequent on remaining target.
 for(int v=1;v<128;v++)if(!inA[v]){int k=0;for(int w=1;w<128;w++)if(!inB[w]&&A.col[v]==B.col[w])k++;
  if(k<best){best=k;x=v;if(k<=1)break;}
 }
 if(best==0)return false;
 for(int i=0;i<n;i++){sA[n+i]=x^sA[i];inA[sA[n+i]]=true;}
 for(int y=1;y<128;y++)if(!inB[y]&&A.col[x]==B.col[y]){
  bool ok=true;for(int i=0;i<n;i++)if(A.col[sA[n+i]]!=B.col[y^sB[i]]){ok=false;break;}
  if(!ok)continue;
  for(int i=0;i<n;i++){sB[n+i]=y^sB[i];inB[sB[n+i]]=true;}
  if(extend(A,B,n*2))return true;
  for(int i=0;i<n;i++)inB[sB[n+i]]=false;
 }
 for(int i=0;i<n;i++)inA[sA[n+i]]=false;return false;
}
bool equiv(const Shape&A,const Shape&B){
 fill(inA,inA+128,false);fill(inB,inB+128,false);inA[0]=inB[0]=true;sA[0]=sB[0]=0;
 return extend(A,B,1);
}
int main(){
 map<vector<int>,vector<int>> buckets;vector<Shape>R;string line;long long total=0;
 while(getline(cin,line)){
  if(line.rfind("KEEP ",0)!=0)continue;
  size_t p=line.find(" cents ");assert(p!=string::npos);
  string q=line.substr(5,p-5);replace(q.begin(),q.end(),',',' ');istringstream a(q);vector<int>S;int x;while(a>>x)S.push_back(x);sort(S.begin(),S.end());assert(S.size()==15);
  q=line.substr(p+7);replace(q.begin(),q.end(),',',' ');istringstream b(q);W cent=0;while(b>>x)cent|=W(1)<<x;
  auto A=make(S);auto&U=buckets[A.sig];int j=-1;
  for(int i:U)if(equiv(A,R[i])){j=i;break;}
  if(j<0){j=R.size();U.push_back(j);R.push_back(A);iota(mapF,mapF+128,0);}
  R[j].count++;for(int i=0;i<128;i++)if(cent>>i&1)R[j].cent|=W(1)<<mapF[i];
  total++;if(total%10000==0)cerr<<"processed "<<total<<" reps "<<R.size()<<" eqnodes "<<eqnodes<<"\n";
 }
 for(int j=0;j<(int)R.size();j++){auto&A=R[j];cout<<j<<" count "<<A.count<<" S ";for(int x:A.S)cout<<x<<",";cout<<" cent ";for(int x=0;x<128;x++)if(A.cent>>x&1)cout<<x<<",";cout<<"\n";}
 cerr<<"total "<<total<<" reps "<<R.size()<<" buckets "<<buckets.size()<<" eqnodes "<<eqnodes<<"\n";
}
