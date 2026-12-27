#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Shape{array<int,32>B,T;array<U,32>col;vector<U>sig;long long count=0;int id;};
Shape make(int id,array<int,32>B,array<int,32>T){
 Shape A;A.B=B;A.id=id;int g=0;for(int i=0;i<32;i++)if(T[i]&1)g^=i;for(int i=0;i<32;i++)A.T[i]=T[i^g];
 for(int v=0;v<32;v++){int b=0,t=0,c=0;for(int i=0;i<32;i++){b+=A.B[i]*A.B[i^v];t+=A.T[i]*A.T[i^v];c+=A.B[i]*A.T[i^v];}
 A.col[v]=U(A.B[v])|(U(A.T[v])<<5)|(U(b)<<10)|(U(t)<<20)|(U(c)<<30)|(U(v==0)<<40);}
 A.sig.assign(A.col.begin(),A.col.end());sort(A.sig.begin(),A.sig.end());return A;
}
int sA[32],sB[32];bool inA[32],inB[32];long long nodes=0;
bool rec(const Shape&A,const Shape&B,int n){
 nodes++;if(n==32)return true;unordered_map<U,int>fq;for(int v=1;v<32;v++)if(!inB[v])fq[B.col[v]]++;
 int x=-1,k=999;for(int v=1;v<32;v++)if(!inA[v]&&fq[A.col[v]]<k){k=fq[A.col[v]];x=v;}if(!k)return false;
 for(int i=0;i<n;i++)sA[n+i]=x^sA[i],inA[sA[n+i]]=true;
 for(int y=1;y<32;y++)if(!inB[y]&&B.col[y]==A.col[x]){
  bool ok=true;for(int i=0;i<n;i++)if(A.col[sA[n+i]]!=B.col[y^sB[i]]){ok=false;break;}if(!ok)continue;
  for(int i=0;i<n;i++)sB[n+i]=y^sB[i],inB[sB[n+i]]=true;if(rec(A,B,2*n))return true;
  for(int i=0;i<n;i++)inB[sB[n+i]]=false;
 }
 for(int i=0;i<n;i++)inA[sA[n+i]]=false;return false;
}
bool eq(const Shape&A,const Shape&B){fill(inA,inA+32,false);fill(inB,inB+32,false);inA[0]=inB[0]=true;sA[0]=sB[0]=0;return rec(A,B,1);}
int main(){int id;array<int,32>B,T;map<vector<U>,vector<int>>D;vector<Shape>R;long long n=0;
 while(cin>>id){for(int&x:B)cin>>x;for(int&x:T)cin>>x;auto A=make(id,B,T);auto&V=D[A.sig];int j=-1;for(int i:V)if(eq(A,R[i])){j=i;break;}if(j<0){j=R.size();V.push_back(j);R.push_back(A);}R[j].count++;n++;}
 for(int i=0;i<(int)R.size();i++){auto&A=R[i];cout<<i<<" raw "<<A.id<<" count "<<A.count<<" B ";for(int x:A.B)cout<<x<<",";cout<<" T ";for(int x:A.T)cout<<x<<",";cout<<"\n";}
 cerr<<"total "<<n<<" reps "<<R.size()<<" nodes "<<nodes<<"\n";
}
