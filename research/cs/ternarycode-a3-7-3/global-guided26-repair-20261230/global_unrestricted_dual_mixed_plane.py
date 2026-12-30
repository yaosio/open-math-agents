"""Exact mixed word/plane implications from a global anticode dual.
For any actual 100-code, sum_x (scale-cover_x) X_x =
100*scale-total_row_weight + sum(weight of empty dual rows).
If a valid chosen partial set B and empty plane row imply the maximum
attainable positive-deficit weight is below RHS + fixed excess, then
B forces that plane occupied. Use a disjoint conflict-clique cover of
eligible deficit vertices, each weighted by max deficit, as safe bound.
Greedy deletion minimizes guard. No code/search assumptions.
"""
import sys,json,itertools as I
from pathlib import Path
from global_unrestricted_anticode_conditional_dual import rows,K,N,ALL,bits,blocked
def bound(P,w):
 # Greedy disjoint conflict cliques, maximum weight in each is exact cap.
 z=0
 while P:
  q=P;mx=0
  while q:
   # high weight first, then high conflict-degree within remaining group.
   v=max(bits(q),key=lambda x:(w[x],(K[x]&q).bit_count()));mx=max(mx,w[v]);P^=1<<v;q&=K[v]
  z+=mx
 return z
F=json.load(open(sys.argv[1]));recs=[]
for j,r in enumerate(F):
 S=r['words'];cover=[0]*N
 for i,z in r['dual']:
  for v in rows[i]:cover[v]+=z
 w=[max(0,r['scale']-v) for v in cover];e=[max(0,v-r['scale']) for v in cover];D=sum(1<<i for i,v in enumerate(w) if v);G=100*r['scale']-r['upper'];Q=[]
 for i,z in r['dual']:
  if i>=2187:Q.append((z,i,sum(1<<v for v in rows[i])))
 Q.sort(reverse=True);seen=set();count=0
 def cert(B,z,mask):
  # If B already intersects the row, implication is trivial; not used.
  if any(mask>>v&1 for v in B):return None
  allowed=ALL&~blocked(B)&~mask;P=D&allowed;g=G+z+sum(e[v] for v in B)
  h=sum(w[v] for v in bits(P))
  if h>=g:h=bound(P,w)
  return h<g,h,g,P.bit_count(),(mask&~blocked(B)).bit_count()
 for x in S:
  B=[v for v in S if v!=x]
  for z,i,mask in Q:
   q=cert(B,z,mask)
   if q is None or not q[0]:continue
   # If no row word can be chosen, pure forbidden set is also implied.
   count+=1
   T=list(B)
   for v in list(T):
    U=[w for w in T if w!=v];p=cert(U,z,mask)
    if p is not None and p[0]:T=U;q=p
   key=(i,tuple(sorted(T)))
   if key in seen:continue
   seen.add(key)
   recs.append(dict(dual=j,row=i,weight=z,words=T,upper=q[1],required=q[2],deficient=q[3],live_row=q[4]))
 print('dual',j,'size',len(S),'planes',len(Q),'raw',count,'distinct',len(seen),'shortest',min((len(q['words']) for q in recs if q['dual']==j),default=0),flush=True)
Path(sys.argv[2]).write_text(json.dumps(recs));print('END',len(recs),'min',min((len(q['words']) for q in recs),default=0),'forced unique',sum(q['live_row']==1 for q in recs),flush=True)
