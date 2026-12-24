"""Independently validate every covered comparison and projected leaf.
Uses the published exact corpus (not a proof of its values)."""
import gzip,json
from projection_bound import reduce,add,below,induced,bits,static,simple_lower,matching_cost,TABLE,solved
from disk_oracle import Oracle
from probe_runnerup import runner
R=json.load(gzip.open('runnerup-rejection-certificate.json.gz','rt'))
O=Oracle('corpus.sqlite');nodes=R['nodes'];seen=set()
def verify(i,expected):
 N=nodes[i];P=tuple(N['P']);k=N['k'];b=N['b'];assert (P,k,b)==expected
 if i in seen:return
 seen.add(i);assert not solved(P,k)
 if 'leaf' in N:
  L=N['leaf'];kind=L[0]
  if kind=='unsolved_zero':assert b==0
  elif kind=='static':assert simple_lower(P,k)==L[1] and L[1]>b
  elif kind=='oracle':assert O.get(P,k)==L[1] and L[1]>b
  elif kind=='projection':
   _,D,U,Q,k2,cost,v=L;Q=tuple(Q);full=(1<<len(P))-1;S=full&~(D|U);B=below(P)
   assert not(D&U) and all(not(B[x]&~D) for x in bits(D)) and all(not(P[x]&~U) for x in bits(U))
   assert induced(P,S)==Q and k2==k-D.bit_count() and 1<=k2<=len(Q)
   assert cost==sum(not(P[x]&(D|S)) for x in bits(D))+sum(not(B[x]&(S|U)) for x in bits(U))
   vv=O.get(Q,k2)
   if vv is None:
    c=matching_cost(Q);assert c is not None
    vv=TABLE[len(Q)][min(k2,len(Q)+1-k2)-1]-c
   assert vv==v and cost+v>b
  else:raise AssertionError(L)
 else:
  assert b>0
  B=below(P);pairs={(x,y) for x in range(len(P)) for y in range(x+1,len(P)) if not((P[x]|B[x])>>y&1)}
  C=N['children'];assert len(C)==len(pairs) and {(x,y) for x,y,z,c in C}==pairs
  for x,y,z,c in C:
   assert z in (0,1) and c<i
   Q,j=reduce(add(P,x,y) if z==0 else add(P,y,x),k)
   verify(c,(Q,j,b-1))
P,k=reduce(runner(False),8);verify(R['root'],(P,k,13))
assert len(seen)==len(nodes)
print('verified every comparison in',len(seen),'reachable restricted-opening rejection nodes')
