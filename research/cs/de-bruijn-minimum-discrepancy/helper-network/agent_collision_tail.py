"""Explicit two-edit route for signature (1,1,4,4,4).
S = 1^a 2 1^b 0 1^c, c∈{2,3}, t=4-c.
Introduce marker 4 t positions from end of b-run; replace 0 by 3.
Cut at marker 4 and translate by -1 to obtain private endpoint.
No reorientation between edits required. Cut-N=-5 ensures gap equality.
"""
from final_collision_repair import *
from verify_force_to_private import same

def main(n):
 P,C,J=seed(n);I=defaultdict(list)
 for pair in json.load(open('base-nonstar-uniform.json')).values():
  for i,e in pair:
   for T,z in e[-1]:
    T=cv(T)
    if tuple(z)!=(1,)*5:I[signature(T)[0]].append(T)
 @lru_cache(None)
 def block(V):return might_core(V)or may_collide(V,PROMO)or any(may_collide(V,T)for T in I[signature(V)[0]])
 L=[s for s in map(cv,json.load(open(f'global-collision-unresolved-{n}.json'))) if signature(s)[0]==(1,1,4,4,4)]
 A=[];U=[]
 for S in L:
  if len(S)!=5 or tuple(a for a,l,p in S)!=(1,2,1,0,1):U.append(S);continue
  x,y,bb,z,c=S;t=4-c[1];Z=(0,)*len(c[2])
  if c[1] not in (2,3) or c[2]!=Z or bb[1]<=t or y!=(2,1,Z) or z!=(0,1,Z):U.append(S);continue
  V=(x,y,(1,bb[1]-t,bb[2]),(4,1,Z))+(((1,t-1,Z),) if t>1 else ())+(z,c)
  W=V[:-2]+((3,1,Z),c)
  H=private_same(W)
  if H is None:U.append(S);continue
  checks=(not free(full(S)),gap(S)==0,free(full(V)),free(full(W)),edit(S,V),edit(V,W),same(W,H),gap(W)==gap(H),source_forall(*expand_base(H)),exact_audit(H)[0],not block(V),not block(W),not block(H),not P.conflict(V),not P.conflict(W),SH.hub_compatible(V),permitted(V)[0],permitted(W)[0])
  if all(checks):
   local=Palette()
   if not local.add(V) or not local.add(W):U.append(S);continue
   assert P.add(V) and P.add(W)
   A.append([[S,S,V,W,H],None])
  else:
   print('FAIL',S,checks);U.append(S)
 print(n,'passed',len(A),'unresolved',len(U),'total',len(L))
 json.dump(A,open(f'agent_collision_tail-attached-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':main(int(sys.argv[1]))
