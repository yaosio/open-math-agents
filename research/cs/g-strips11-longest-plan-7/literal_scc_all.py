"""All internal SCC graphs with the paper50's degree-pair profile;
not restricted to its arcs. No within-SCC complementary pair in solver."""
from literal_core_topologies import topologies,build
from collections import Counter
from itertools import permutations
from pathlib import Path
def strong(n,E):
 R=[{i}for i in range(n)]
 for a,b in E:R[a].add(b)
 for k in range(n):
  for i in range(n):
   if k in R[i]:R[i]|=R[k]
 return all(len(x)==n for x in R)
def comp(n,k,profile):
 A=[]
 for T in topologies(n,k):
  E,_=build(n,T);out=Counter(a for a,b in E);inc=Counter(b for a,b in E)
  if not strong(n,E):continue
  es=set(E);G=[p for p in permutations(range(n))if set((p[a],p[b])for a,b in E)==es]
  A.append((E,G,sorted((out[i],inc[i])for i in range(n))==sorted(profile)))
 return A
C6=comp(6,2,[(1,1)]*4+[(2,2)]*2);C5=comp(5,3,[(1,2)]*2+[(2,1)]*2+[(2,2)])
A=[]
for E,G,same6 in C6:
 for F,H,same5 in C5:
  for v in range(5):
   if v!=min(p[v]for p in H):continue
   es=E+[(6,7),(7,8),(8,6)]+[(a+9,b+9)for a,b in F]+[(6,v+9)]
   aut=[]
   for p in G:
    if p!=tuple(range(6)):aut.append(list(p)+list(range(6,14)))
   for p in H:
    if p[v]==v and p!=tuple(range(5)):aut.append(list(range(9))+[a+9 for a in p])
   assert len(es)==len(set(es))==20 and all({(p[a],p[b])for a,b in es}==set(es)for p in aut)
   A.append((es,aut,int(same6)+int(same5)))
A.sort(key=lambda a:-a[2])
with open('literal-scc-all-n7.txt','w')as f:
 print(7,len(A),file=f)
 for E,G,_ in A:
  print(len(E),len(G),file=f)
  for a,b in E:print(a,b,file=f)
  for p in G:print(*p,file=f)
print('component structures',len(C6),len(C5),'cross-arc orbit templates',len(A),'priority counts',Counter(x[2]for x in A))
