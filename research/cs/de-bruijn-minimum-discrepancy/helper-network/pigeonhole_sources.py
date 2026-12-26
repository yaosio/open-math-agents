"""Cover large-order affine source families by a handful of overlapping
shifted cones, rather than splitting every residue and small base.
If base N=b and pump lengths c_i, N>=M implies at least one
 t_i >= floor((M-b-1)/(d*c_i))+1. A universal route on EACH shifted
cone therefore covers all large N. Overlap is harmless with a shared
palette. This is a discovery pilot; negative leaves remain obligations.
"""
from ambiguous_halo import *
from pathlib import Path
from canonical_U_symbolic import gap_coeff
from compact_pump_contacts import compact_orient
from exception_rotate_direct import route,rotated_route

def cover(S,M=17):
 b=sum(l for a,l,P in S);d=len(S[0][2])
 if b>=M:yield S;return
 if not d:return
 c=[sum(P[i]for a,l,P in S)for i in range(d)]
 assert min(c)>0
 for i,x in enumerate(c):
  k=(M-b-1)//(d*x)+1
  yield tuple((a,l+k*P[i],P)for a,l,P in S)

def solve(n,kind,limit):
 B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 @lru_cache(maxsize=100000)
 def blocked(S):return might_core(S)or any(may_collide(S,T)for T in I[signature(S)[0]])
 orig_terminal=SH.terminal;orig_compatible=SH.hub_compatible
 def terminal(S):
  if blocked(S):return None
  h=private_same(S)
  if h is not None:return h
  if exact_audit(S)[0]:return orig_terminal(S)
  return None
 SH.terminal=terminal;SH.hub_compatible=lambda S:not blocked(S)and orig_compatible(S);SH.reserve_audit=permitted
 P=Palette()
 files=['nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json']
 for f in files:
  if not Path(f).exists():continue
  for H in json.load(open(f)):
   for v in H[1::2]if 'canonical' in f else H[1:-1]:assert P.add(cv(v))
 S=[cv(s)for s in json.load(open(kind+'-symbolic-bases.json'))];C=Counter();A=[];U=[];t=monotonic()
 for j,s in enumerate(S):
  if all_core(s):C['core']+=1;continue
  if kind=='collision-source' and (route(s)or rotated_route(s)):C['prior direct']+=1;continue
  L=list(cover(s));F=[]
  for V in L:
   if all_core(V):C['cone core']+=1;continue
   h=SH.search_halo(V,P,limit)
   if h is None:
    Vs=set(compact_orient(V));Vs.discard(V)
    for T in sorted(Vs,key=halo_score,reverse=True)[:6]:
     h=SH.search_halo(T,P,limit)
     if h:break
   if h:A.append([V]+h);C['cone path']+=1
   else:F.append(V);C['cone unresolved']+=1
  if F:U.extend(F);C['source unresolved']+=1
  else:C['source covered']+=1
  if j%5==0:print(n,kind,j,len(S),C,'sec',round(monotonic()-t,3),flush=True)
 print(n,kind,'PIGEONHOLE',C,'sec',round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'pigeonhole-{kind}-attached-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'pigeonhole-{kind}-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':solve(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]))
