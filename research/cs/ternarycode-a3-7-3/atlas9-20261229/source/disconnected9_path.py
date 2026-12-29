"""Exact list obstruction table and only 14 outside sets for a P3 component at nine vertices."""
from verify_connected_atlas import *
from itertools import product,combinations
from math import comb
S=list(product(range(3),repeat=2));CM=[sum(1<<j for j,v in enumerate(S) if all(a!=b for a,b in zip(u,v))) for u in S]
L={k:[x for x in range(512) if x.bit_count()==k] for k in range(3,10)}
T={(a,b):max(sum(not (x:=l&c) or not (y:=r&c) or (x==y and x.bit_count()==1) for c in CM) for l in L[a] for r in L[b]) for a,b in product(range(3,10),repeat=2)}
Q=[(a,b,c) for a,b,c in product(range(7),repeat=3) if 9-b<=T[9-a,9-c]]
mins=[q for q in Q if not any(r!=q and all(a<=b for a,b in zip(r,q)) for r in Q)]
A,B,C=81,0,27;G=collections.defaultdict(list)
for x in range(243):
 if min(E[A,x],E[B,x],E[C,x])<2:continue
 m=sum(1<<i for i,v in enumerate((A,B,C)) if E[v,x]==2);G[m].append(x)
gg=sorted(G.items(),reverse=True);counts=[]
def rec(i,n,a,b,c,r):
 if i==len(gg):
  if n==6 and any(a>=x and b>=y and c>=z for x,y,z in mins):counts.append(r)
  return
 m,V=gg[i]
 for j in range(min(len(V),6-n)+1):
  rec(i+1,n+j,a+j*int(bool(m&1)),b+j*int(bool(m&2)),c+j*int(bool(m&4)),r+[j])
rec(0,0,0,0,0,[]);raw=0;bad={};imposs=0
for cnt in counts:
 for p in product(*(combinations(V,n) for (m,V),n in zip(gg,cnt))):
  O=sum(p,());q=(A,B,C)+O;raw+=1
  if feasible(q):continue
  imposs+=1
  if all(feasible(q[:j]+q[j+1:]) for j in range(9)):bad[canonical(q)]=q
print('minimum cross counts',mins,'outside candidates',raw,'infeasible',imposs,'minimal',len(bad))
assert raw==14
json.dump([[list(map(int,F[x])) for x in q] for q in bad.values()],open('/tmp/a373-disconnected9-path-bad.json','w'))
