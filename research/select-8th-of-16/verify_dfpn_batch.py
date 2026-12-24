"""Independent verifier for affirmative native comparison-DAG certificates.
Terminal upper bounds are external checked contracts, published exact
corpus, or known antichain algorithm upper. All joins checked by explicit
poset transitions and full isomorphism. No reliance on proof numbers.
"""
import sys,json,collections,os
from backward_contracts import U
from projection_bound import add,TABLE,solved,below
from disk_oracle import normalize,degree_key,iso
from forward_lower import same
U0=U()
files=['combined-upper.json']
if os.environ.get('SELECTION_UPPER_EXTRA_JSON'):files.append(os.environ['SELECTION_UPPER_EXTRA_JSON'])
for f in files:
 for P,k,v,src in json.load(open(f)):U0.insert(tuple(P),k,v,src)
D=json.load(open(sys.argv[1]));A=D['nodes'];done=set();types=collections.Counter()
def upper(P,k):
 if solved(P,k):return 0
 v,src=U0.get(P,k)
 P,k=normalize(P,k)
 n=len(P);kk=min(k,n+1-k)
 # Mid-rank direct and order-dual records can both exist with different
 # verified upper bounds. Take the minimum, not the first match.
 if k==n+1-k:
  Q=below(P)
  for R,j,u,_ in U0.buckets.get(degree_key(Q,k),()):
   if iso(Q,R):v=u if v is None else min(v,u)
 fallback=TABLE[n][kk-1] if n<16 else (29 if kk==8 else 28 if kk==7 else n*(n-1)//2)
 return fallback if v is None else min(v,fallback)
def verify(i):
 assert 0<=i<len(A)
 if i in done:return
 p=A[i];P=tuple(p['P']);k=p['k'];b=p['b'];assert b>=0
 if 'pair' not in p:
  assert upper(P,k)<=b,(i,P,k,b,upper(P,k))
  types['external upper leaves']+=1
 else:
  x,y=p['pair'];c,d=p['children'];assert x!=y and not((P[x]>>y&1)or(P[y]>>x&1))
  for j,C in [(c,add(P,x,y)),(d,add(P,y,x))]:
   q=A[j];R,r=normalize(C,k)
   assert same(R,r,tuple(q['P']),q['k']) and q['b']==b-1
   verify(j)
  types['comparison joins']+=1
 done.add(i)
roots=D.get('roots',[D['root']]);assert roots and roots[0]==D['root']
for i in roots:verify(i)
assert len(done)==len(A)
print('VERIFIED conditional upper proof:',len(done),dict(types),'root',A[D['root']]['k'],len(A[D['root']]['P']),'budget',A[D['root']]['b'])
