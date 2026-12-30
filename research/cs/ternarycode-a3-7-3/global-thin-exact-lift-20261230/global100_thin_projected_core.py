"""Thin occupancy core for exact lift: all 21 five-projection bit maps
share exact 4-cell counts. The overlap graph is connected, so one total
100 enforces all21 totals; no smaller binary marginals required. No seven-word selection variables. SAT is only
an abstract profile, UNSAT independently replayed would resolve size100.
"""
import itertools as I,json,sys
from cnf_counter import CNF
from binary_count import full,xor2,and2,le,ge,exact
from global100_line_intersection_parity import F,ix
C=CNF(0);O={};B={}
def sum_bits(rows):
 Q=[[] for _ in range(max(map(len,rows)))]
 for r in rows:
  for i,x in enumerate(r):Q[i].append(x)
 i=0
 while i<len(Q):
  while len(Q[i])>2:
   a,b,c=Q[i][-3:];Q[i][-3:]=[];s,z=full(C,a,b,c);Q[i].append(s)
   if i+1==len(Q):Q.append([])
   Q[i+1].append(z)
  i+=1
 out=[];carry=None
 for q in Q:
  v=list(q)+([carry] if carry is not None else [])
  if len(v)==3:s,carry=full(C,*v)
  elif len(v)==2:s=xor2(C,*v);carry=and2(C,*v)
  elif len(v)==1:s=v[0];carry=None
  else:s=-C.true;carry=None
  out.append(s)
 if carry is not None:out.append(carry)
 return out
def eq(a,b):
 for i in range(max(len(a),len(b))):
  x=a[i] if i<len(a) else -C.true;y=b[i] if i<len(b) else -C.true
  C.add(-x,y);C.add(x,-y)
def outlog(t):print(t,'nv',C.n,'nc',len(C.C),flush=True)
for T in I.combinations(range(7),5):
 for q in F:O[T,q]=[C.var()]
for T in I.combinations(range(7),4):
 for q in I.product(range(3),repeat=4):
  u=[C.var() for _ in range(3)];O[T,q]=u;a,b,c=u
  C.add(-b,a);C.add(-c,b)
  v=C.var();C.add(-v,a);C.add(-v,-b,c);C.add(-a,b,v);C.add(-c,v)
  B[T,q]=[v,b]
  for j in range(7):
   if j in T:continue
   S=tuple(sorted(T+(j,)));k=S.index(j);x=[O[S,q[:k]+(s,)+q[k:]][0] for s in range(3)]
   C.add(-a,*x);C.add(c,*[-z for z in x])
   for z in x:C.add(-z,a);C.add(-c,z)
   for x1,x2 in I.combinations(x,2):C.add(-x1,-x2,b);C.add(-b,x1,x2)
outlog('all exact 4-counts and projection bits')
# The graph of 5-coordinate subsets with 4-coordinate intersection
# is connected. Summing shared four-cell counts therefore makes every
# 5-projection total equal. One projection total exactly100 suffices.
S0=tuple(range(5));exact(C,sum_bits([[O[S0,q][0]] for q in F]),100)
outlog('one total100, propagated to all21 by four-overlap channels')
# E3 exact from 4-cell counts; proven global necessary bounds.
e=sum_bits([u[1:] for (T,q),u in O.items() if len(T)==4]);ge(C,e,773);le(C,e,1249)
outlog('global distance-three pair bounds')
# At occupied points active-line degree constraints enforce <=4:
# each color has at most two incident visible neighbors.
# At every point at most9 immediate neighbors can be occupied since
# their hidden labels are all distinct. No counter: one forbidden10 mask.
for T in I.combinations(range(7),5):
 for q in F:
  U=[O[T,q[:i]+(a,)+q[i+1:]][0] for i in range(5) for a in range(3) if a!=q[i]]
  C.add(*[-x for x in U])
outlog('all projected vacant sphere clauses; active degree via line colors')
# Normalize a distance-three pair to agree on first four axes.
# Every size100 code has E3 positive. Translation/sign normalization puts
# those words at 0000000 and 0000111, so all their projected bits are true.
for T in I.combinations(range(7),5):
 for w in [(0,)*7,(0,0,0,0,1,1,1)]:C.add(O[T,tuple(w[j] for j in T)][0])
# Add exact previously verified mask atlas supplied by caller.
masks=set()
for path in sys.argv[2:]:
 d=json.load(open(path))
 if isinstance(d,dict):Q=d['small']+d['large']
 else:Q=[x['mask'] if isinstance(x,dict) else x for x in d]
 masks.update(tuple(sorted(v)) for v in Q)
for T in I.combinations(range(7),5):
 U=[O[T,q][0] for q in F]
 for v in sorted(masks):C.add(*[-U[i] for i in v])
outlog('verified masks '+str(len(masks)))
out=sys.argv[1];C.dump(out)
json.dump(dict(nv=C.n,nc=len(C.C),occ=[[T,q,u] for (T,q),u in O.items()],binary=[[T,q,u] for (T,q),u in B.items()]),open(out+'.map','w'))
