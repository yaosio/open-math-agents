"""Split pump parameters mod5; rotated star contact can use any
twisted cut with cut+qN=0 mod5. This choice is now uniform
on each residue family, without enumerating orders."""
from exception_rotate_direct import *
from itertools import product
def residue_split(S):
 d=len(S[0][2])
 for r in product(range(5),repeat=d):
  yield tuple((a,l+sum(x*y for x,y in zip(P,r)),tuple(5*x for x in P))for a,l,P in S)
def solve(name):
 S=[tuple((a,l,tuple(P))for a,l,P in s)for s in json.load(open(name+'-symbolic-bases.json'))]
 C=Counter();A=[];B=[];st=time.monotonic()
 for j,s in enumerate(S):
  r=route(s)or rotated_route(s)
  if r:A.append((s,r[0]));C['unsplit '+r[1]]+=1;continue
  for u in residue_split(s):
   r=route(u)or rotated_route(u)
   if r:A.append((u,r[0]));C[r[1]]+=1
   else:B.append(u);C['unresolved']+=1
  if j%100==0:print(name,j,C,'sec',round(time.monotonic()-st,3),flush=True)
 print(name,'RESIDUE',C,'secs',round(time.monotonic()-st,3),flush=True)
 json.dump(A,open(name+'-exception-residue-attached.json','w'),separators=(',',':'));json.dump(B,open(name+'-exception-residue-unresolved.json','w'),separators=(',',':'))
if __name__=='__main__':
 for name in sys.argv[1:]:solve(name)
