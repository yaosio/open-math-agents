"""Exact inclusion-exclusion and independent OR-mask DP for one-hit projected occupancy constraints."""
from projected_ball_prune import *
from math import comb
import json,time
def methods(P):
 U=set(P);n=len(P);k=n-100;bits={x:1<<i for i,x in enumerate(P)};sets=[]
 for c in range(243):
  z=B[c]&U;d=len(z)-9
  if d>0:
   if d!=1:return None
   sets.append(z)
  if c in U:
   z=N[c]&U;d=len(z)-4
   if d>0:
    if d!=1:return None
    sets.append(z|{c})
 sets=list({frozenset(x) for x in sets});m=len(sets)
 if m>20:return None
 zz=[sum(bits[x] for x in s) for s in sets];T=[0]*(1<<m);ans=0;t=time.monotonic()
 for mask in range(1<<m):
  if mask:
   b=mask&-mask;T[mask]=T[mask^b]|zz[b.bit_length()-1]
  a=n-T[mask].bit_count()
  if a>=k:ans+=(-1 if mask.bit_count()&1 else 1)*comb(a,k)
 dt=time.monotonic()-t;t=time.monotonic()
 # Independent grouped-by-membership OR mask DP, exact binomial multiplicity.
 G=Counter(sum(1<<i for i,S in enumerate(sets) if x in S) for x in P);D={(0,0):1}
 for v,num in G.items():
  E={}
  for (a,s),c in D.items():
   for j in range(min(num,k-a)+1):
    q=(a+j,s|(v if j else 0));E[q]=E.get(q,0)+c*comb(num,j)
  D=E
 ans2=D.get((k,(1<<m)-1),0);assert ans==ans2
 return ans,m,len(G),dt,time.monotonic()-t
if __name__=='__main__':
 for i,r in sorted(enumerate(json.load(open('/tmp/a373-projection-union-align.json'))),key=lambda x:len(x[1]['union'])):
  if len(r['union'])>110:continue
  n=len(r['union']);v=methods(r['union']);print(i,n,'raw',comb(n,100),'exact',v,flush=True)
