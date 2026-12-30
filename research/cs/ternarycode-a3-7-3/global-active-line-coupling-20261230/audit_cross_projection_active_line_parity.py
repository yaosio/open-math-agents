"""Independent actual-code check of the global line-color identities."""
import itertools as I,json,collections
from pathlib import Path
W=list(I.product(range(3),repeat=7));P=list(I.combinations(range(7),5));T4=list(I.combinations(range(7),4))
parents=json.load(open('/tmp/a373-parent-five-extensions.json'))['parents']
total=edges=0;fcounts=collections.Counter();ecounts=collections.Counter()
for C in parents:
 B={}
 for T in T4:
  K=tuple(i for i in range(7) if i not in T);D=collections.defaultdict(list)
  for x in C:D[tuple(W[x][i] for i in T)].append(W[x])
  for p,V in D.items():
   assert len(V)<=3
   if len(V)<2:continue
   assert all(len({v[i] for v in V})==len(V) for i in K)
   h=[]
   for j in K:
    a,b=[i for i in K if i!=j]
    s={(v[a]+v[b])%3 for v in V};t={(v[a]-v[b])%3 for v in V};assert sorted((len(s),len(t)))==[1,len(V)]
    S=tuple(sorted(T+(j,)));B[T,p,j]=(S,len(s)>1,{tuple(v[i] for i in S) for v in V});h.append(len(s)>1)
   assert sum(h)%2==1
 f=len(B)//3;total+=f;fcounts[f]+=1;e=0
 H=collections.defaultdict(list)
 for k,(S,h,V) in B.items():
  for x in V:H[S,x].append((k,h,len(V)))
 for z,A in H.items():
  for c in (False,True):assert sum(n-1 for _,h,n in A if h==c)<=2
  for (_,h,n),(_,h2,m) in I.combinations(A,2):
   if n==3 or m==3:assert h!=h2;e+=1
 edges+=e;ecounts[e]+=1
print('parents',len(parents),'full fibers',total,'intersections',edges,'full count hist',sorted(fcounts.items()),'edge hist',sorted(ecounts.items()))
