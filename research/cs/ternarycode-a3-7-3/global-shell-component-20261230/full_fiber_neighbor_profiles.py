"""Exact neighbor row capacities for all eleven largest-fiber isometry types.
Two neighbors differing in same prefix axis require tail distance>=2,
so union consists of two disjoint tail min-distance3 cliques, cross d>=2.
All other neighbors are at different prefix axes, so tails merely distinct.
"""
import json,sys,itertools as it,collections as C
P=list(it.product(range(3),repeat=4));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
J=json.load(open(sys.argv[1]))['reps'];out=[]
for i,(sel,H,T,a,words) in enumerate(J):
 Q=[tuple(w[3:]) for w in words];V=[z for z in P if all(D(z,x)>=2 for x in Q)];n=len(V)
 A=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=3) for x in V]
 B=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=2) for x in V]
 cliques=[[] for _ in range(H+1)]
 def rec(m,L,allow):
  k=m.bit_count();cliques[k].append((m,allow))
  if k==H:return
  while L:
   b=L&-L;L-=b;j=b.bit_length()-1;rec(m|b,L&A[j],allow&B[j])
 rec(0,(1<<n)-1,(1<<n)-1)
 caps=[]
 # Pair size profiles: enumerate all A, find maximal size B compatible.
 for h,c in enumerate(cliques):
  cap=-1
  for m,allow in c:
   for k in range(H,cap,-1):
    if any(b&allow==b for b,_ in cliques[k]):
     cap=k;break
   if cap==H:break
  caps.append(cap)
 print(i,'H',H,'hole count',n,'cliques',[len(q) for q in cliques],'maxB by exact A size',caps,flush=True)
 out.append(dict(id=i,H=H,holes=V,clique_counts=list(map(len,cliques)),max_B=caps))
json.dump(out,open(sys.argv[2],'w'),indent=1)
