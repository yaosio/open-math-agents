#pragma once
#include<bits/stdc++.h>
// The complete embeddable vertex-critical graph types <=7 from the
// independently audited atlas (labeled mask order lex i<j).
template<size_t K> std::vector<std::bitset<K>> criticalMotifs(const std::array<std::bitset<K>,K>&adj,int n,int limit){
 using B=std::bitset<K>;std::unordered_set<B>seen;std::vector<B>out;B all;for(int i=0;i<n;i++)all.set(i);
 for(auto [k,mask]:std::vector<std::pair<int,unsigned>>{{4,63},{6,7071},{7,378106},{7,380278},{7,384697},{8,139410032},{8,149633648},{8,182614384},{8,206518896},{8,207010416},{8,220641904}}){bool pat[8][8]={};int e=0;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)pat[i][j]=pat[j][i]=(mask>>e++)&1;
 int x=-1,y=-1;for(int i=0;i<k&&x<0;i++)for(int j=i+1;j<k;j++)if(pat[i][j]){x=i;y=j;break;}
 std::array<int,8>A;A.fill(-1);
 std::function<void(int,B)> dfs=[&](int l,B used){if((int)out.size()>=limit)return;if(l==k){if(seen.insert(used).second)out.push_back(used);return;}int best=-1,c=n+1;B qbest;
  for(int i=0;i<k;i++)if(A[i]<0){B q=all&~used;for(int j=0;j<k;j++)if(A[j]>=0)q&=pat[i][j]?adj[A[j]]:~adj[A[j]];int m=q.count();if(m<c){best=i;c=m;qbest=q;}if(!c)return;}
  for(int v=qbest._Find_first();v<n;v=qbest._Find_next(v)){A[best]=v;auto u=used;u.set(v);dfs(l+1,u);A[best]=-1;}
 };
 for(int i=0;i<n&&(int)out.size()<limit;i++)for(int j=adj[i]._Find_first();j<n&&(int)out.size()<limit;j=adj[i]._Find_next(j)){A[x]=i;A[y]=j;B u;u.set(i).set(j);dfs(2,u);A[x]=A[y]=-1;}
 }
 return out;
}
