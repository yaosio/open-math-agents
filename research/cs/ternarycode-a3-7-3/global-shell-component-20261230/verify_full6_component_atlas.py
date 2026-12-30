"""Universal adjacent six-fiber closure, independent of code size.
The four six-tail representatives are the complete full-isometry quotient
in global100_full_fiber_anchor.py. Enumerate all six-clique neighbors.
"""
import itertools as I,json,sys
P=list(I.product(range(3),repeat=4));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=json.load(open(sys.argv[1]))['reps']
def neighbors(Q):
 V=[z for z in P if all(D(z,x)>=2 for x in Q)];out=[]
 def rec(S,V):
  if len(S)==6:out.append(tuple(sorted(S)));return
  for i,z in enumerate(V):
   if len(S)+len(V)-i<6:break
   rec(S+[z],[w for w in V[i+1:] if D(z,w)>=3])
 rec([],V);return out
hist=[]
for i,(sel,H,T,a,w) in enumerate(A):
 if H!=6:continue
 Q=tuple(sorted(tuple(z[3:]) for z in w));R=neighbors(Q);hist.append(len(R));print(i,'six-neighbors',len(R),flush=True)
 if R:
  S=[Q]+R;assert len(S)==3
  assert all(not(set(a)&set(b)) for a,b in I.combinations(S,2))
  for a in S:assert set(neighbors(a))==set(S)-{a}
assert sorted(hist)==[0,0,0,2]
print('only one exceptional six-type; three pairwise disjoint six-sets form a closed neighbor triple')
print('In any triple projection, every connected full6 component with an edge uses these three sets. Every vertex has <=2 full6 neighbors, and any simple path of length divisible by3 has endpoint prefix distance3; forced cycling of three colors.')
