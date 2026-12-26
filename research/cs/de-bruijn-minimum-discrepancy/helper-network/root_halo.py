"""Last private-root obligations: use the globally coherent halo
palette instead of insisting every intermediate is a private helper.
The starting root need only connect where it is unambiguous and not a
blocked core/bridge. New halo vertices are universally certified.
"""
from boundary_halo import *
from affine_containment import cv
from symbolic_core_catalogue import all_core,match_template
from exception_residue_rotate import residue_split
from exception_canonical_symbolic import split_min
from force_to_private import private_same
from collections import Counter,defaultdict
from itertools import product

def order_partition(S,n):
 # Separate N mod4 base choices by splitting each pump parameter mod4.
 d=len(S[0][2]);R={0,1} if n==5 else {2,3}
 N=sum(l for a,l,P in S);NN=tuple(sum(P[j] for a,l,P in S)for j in range(d))
 if all(x%4==0 for x in NN):
  if N%4 in R:yield S
  return
 # Only split parameters influencing N modulo4, at their least period.
 from math import gcd
 periods=tuple(4//gcd(4,x)for x in NN)
 for t in product(*(range(v)for v in periods)):
  if (N+sum(a*b for a,b in zip(NN,t)))%4 not in R:continue
  yield tuple((a,l+sum(x*y for x,y in zip(P,t)),tuple(x*y for x,y in zip(P,periods)))for a,l,P in S)

def solve_root(n,limit):
 B=json.load(open('base-nonstar-uniform.json'));bridges=[cv(T)for i,e in B[str(n)]for T,z in e[-1] if tuple(z)!=(1,)*5]
 I=defaultdict(list)
 for S in bridges:I[signature(S)[0]].append(S)
 @lru_cache(maxsize=150000)
 def blocked(S):return might_core(S)or any(may_collide(S,T)for T in I[signature(S)[0]])
 original_terminal=SH.terminal; original_compatible=SH.hub_compatible
 SH.terminal=lambda S:None if blocked(S)else original_terminal(S)
 SH.hub_compatible=lambda S:not blocked(S)and original_compatible(S)
 P=Palette()
 for file in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json'):
  for H in json.load(open(file)):
   nodes=H[1::2]if 'canonical' in file else H[1:-1]
   for s in nodes:assert P.add(cv(s))
 A=set()
 for s,_ in json.load(open('symbolic-retry-unresolved.json')):
  for U in split_min(cv(s),17):
   if sum(l for a,l,P in U)>=17:A.add(U)
 A=sorted(A,key=lambda s:(len(s[0][2]),sum(l for a,l,P in s),s));C=Counter();paths=[];U=[];t=monotonic();print('ROOT',n,'families',len(A),flush=True)
 # Treat each base variant independently. A route proved for the
 # SUPERSET of all N is valid on the relevant N mod4 domain.
 # Only split residue classes after an unsplit proof fails.
 def attempt(S):
  if all_core(S)or any(match_template(S,T)for T in bridges):return 'covered core/bridge',None
  h=SH.terminal(S)
  if h is not None:return 'direct',[S,h]
  h=SH.search_halo(S,P,limit)
  return ('path',h) if h is not None else ('unresolved',None)
 for j,S in enumerate(A):
  r,h=attempt(S)
  if r=='unresolved' and S[0][2]:
   found=[]
   for V in residue_split(S):
    rr,hh=attempt(V);C['residue '+rr]+=1
    if hh:paths.append(hh)
    elif rr=='unresolved':U.append(V)
   C['split']+=1
  else:
   C[r]+=1
   if h:paths.append(h)
   elif r=='unresolved':U.append(S)
  if j%10==0:print(n,j,len(A),C,'sec',round(monotonic()-t,3),flush=True)
 print(n,'ROOT HALO',C,'sec',round(monotonic()-t,3),flush=True)
 json.dump(paths,open(f'root-halo-attached-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'root-halo-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':solve_root(int(sys.argv[1]),int(sys.argv[2]))
