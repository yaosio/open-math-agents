"""All-order near-collision root families. An edit in a run is
either in its fixed base block or in a repeated pump block.
Split the pump count at the edited block; the same split is
used in every other segment. Solve new source mean symbolically."""
from collision_symbolic_bases import *
def canonseg(S):
 out=[]
 for a,l,P in S:
  if not l and not any(P):continue
  if out and out[-1][0]==a:
   x,b,Q=out.pop();out.append((x,b+l,tuple(u+v for u,v in zip(P,Q))))
  else:out.append((a,l,P))
 if not out:return ()
 cols=sorted(set(tuple(P[i]for a,l,P in out)for i in range(len(out[0][2]))))
 cols=[c for c in cols if any(c)]
 return tuple((a,l,tuple(c[j]for c in cols))for j,(a,l,P)in enumerate(out))
def edit_families(S):
 d=len(S[0][2]);Z=(0,)*d;head=S[0][0]
 for j,(a,l,P)in enumerate(S):
  if j==0:continue
  for y in range(5):
   if y==a or y==head:continue
   for k in range(l):
    yield canonseg(S[:j]+[(a,k,Z),(y,1,Z),(a,l-1-k,P)]+S[j+1:])
   for i,p in enumerate(P):
    if not p:continue
    def newseg(r):
     x,b,Q=r
     return x,b+Q[i],Q+(Q[i],)
    Z1=Z+(0,)
    for k in range(p):
     L=tuple(x if h<=i else 0 for h,x in enumerate(P))+(0,)
     R=tuple(x if h>i else 0 for h,x in enumerate(P))+(p,)
     yield canonseg(list(map(newseg,S[:j]))+[(a,l+k,L),(y,1,Z1),(a,p-1-k,R)]+list(map(newseg,S[j+1:])))
def supports(S):
 d=len(S[0][2]);relevant={i for a,l,P in S if not l for i,p in enumerate(P)if p}
 ordered=sorted(relevant)
 for X in product((0,1),repeat=len(ordered)):
  flags=dict(zip(ordered,X));inds=[i for i in range(d)if flags.get(i,1)]
  out=[]
  for a,l,P in S:
   base=l+sum(P[i]*flags[i]for i in ordered)
   Q=tuple(P[i]for i in inds)
   if base:out.append((a,base,Q))
   else:assert not any(Q)
  yield canonseg(out)
def normalized(S):
 d=len(S[0][2]);b=S[0][0];T0=tuple(x for x,l,P in S[1:])
 if b in T0 or not free((b,)+T0):return
 for I in (-1,0):
  L={a%5:a for a in range(I,I+4)}
  if any(a not in L for a in T0):continue
  tail=[(L[x],l,P)for x,l,P in S[1:]]
  A0=1-sum((x-1)*l for x,l,P in tail)
  C=tuple(-sum((x-1)*P[j]for x,l,P in tail)for j in range(d))
  for A in range(I,I+4):
   if A%5==b:continue
   W=(A,)+tuple(x for x,l,P in tail)
   if I in W and I+3 in W and W.index(I+3)<len(W)-1-W[::-1].index(I):continue
   if free(tuple(x%5 for x in W)):continue
   if not any(C):
    if A==A0:yield canonseg(S)
    continue
   for z,R in irreducibles(C,A-A0):
    yield canonseg([(a,l+sum(x*y for x,y in zip(P,z)),tuple(sum(x*y for x,y in zip(P,r))for r in R))for a,l,P in S])
def main():
 t=time.monotonic();pairs=json.load(open('collision-symbolic-bases.json'))
 C={canonseg([(a,l,tuple(P))for a,l,P in S])for pair in pairs for S in pair};Q=set()
 for j,S in enumerate(C):
  for T in edit_families(list(S)):
   for V in supports(T):
    for W in normalized(V):Q.add(W)
  if j%100==0:print('orientations',j,'near families',len(Q),'sec',round(time.monotonic()-t,3),flush=True)
 print('ALL NEAR FAMILIES',len(Q),'from',len(C),'collision orientation templates','pump histogram',Counter(len(S[0][2])for S in Q),'max base',max(sum(l for a,l,P in S)for S in Q),'sec',round(time.monotonic()-t,3),flush=True)
 json.dump(sorted(Q),open('near-symbolic-bases.json','w'),separators=(',',':'))
if __name__=='__main__':main()
