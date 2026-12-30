// Independent exact canonicalization of one-defect near100 under
// all ambient isometries by anchoring its unique conflicting pair.
// Much slower than WL but simple and independent.
#include<bits/stdc++.h>
using namespace std;using Code=array<int,100>;int F[2187][7];
int hd(int a,int b){int d=0;for(int k=0;k<7;k++)d+=F[a][k]!=F[b][k];return d;}
Code norm(Code A){
 int a=-1,b=-1,n=0;for(int i=0;i<100;i++)for(int j=i+1;j<100;j++)if(hd(A[i],A[j])<3){a=A[i];b=A[j];n++;}assert(n==1);Code best;best.fill(INT_MAX);
 for(int flip=0;flip<2;flip++,swap(a,b)){
  vector<int>D,E;for(int k=0;k<7;k++)(F[a][k]!=F[b][k]?D:E).push_back(k);
  do{auto q=E;do{
   for(int m=0;m<(1<<(int)q.size());m++){
    vector<int>axes=D;axes.insert(axes.end(),q.begin(),q.end());int sign[7];for(int k:D)sign[k]=(F[b][k]-F[a][k]+3)%3==1?1:2;for(int k=0;k<(int)q.size();k++)sign[q[k]]=1+(m>>k&1);
    Code B;for(int i=0;i<100;i++){int z=0;for(int k:axes)z=3*z+(F[A[i]][k]-F[a][k]+3)*sign[k]%3;B[i]=z;}sort(B.begin(),B.end());best=min(best,B);
   }
  }while(next_permutation(q.begin(),q.end()));}while(next_permutation(D.begin(),D.end()));
 }
 return best;
}
int main(){for(int i=0;i<2187;i++){int x=i;for(int k=6;k>=0;k--)F[i][k]=x%3,x/=3;}Code a,b;for(int&w:a)cin>>w;for(int&w:b)cin>>w;assert(norm(a)==norm(b));cout<<"INDEPENDENT UNIQUE-DEFECT CANONICAL ISOMETRY VERIFIED"<<endl;}
