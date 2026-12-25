#include<bits/stdc++.h>
using namespace std;
int main(){array<int,3>p{0,1,2};int w[6]={1,10,100,1000,10000,100000};vector<array<array<int,10>,6>>rel;
 do {array<array<int,10>,6> R{};for(int e=0;e<6;e++){int i=e/2,e2=2*p[i]+e%2;vector<int>old,newv;for(int j=0;j<3;j++){if(j!=i)old.push_back(j);if(j!=p[i])newv.push_back(j);}for(int g=0;g<10;g++){int h=0;if(g==9)h=9;else{int q=g;for(int j=0;j<2;j++){int x=q%3;q/=3;int k=find(newv.begin(),newv.end(),p[old[j]])-newv.begin();h+=x*(k==0?1:3);}}R[e][g]=h*w[e2];}}rel.push_back(R);}while(next_permutation(p.begin(),p.end()));
 int reps=0;for(int a=0;a<1000000;a++){int digits[6],b=a;for(int&i:digits){i=b%10;b/=10;}bool minimal=true;for(auto&r:rel){int c=0;for(int i=0;i<6;i++)c+=r[i][digits[i]];if(c<a){minimal=false;break;}}reps+=minimal;}
 cout<<"independent direct n3 graph orbit enumeration "<<reps<<endl;assert(reps==167500);
}
