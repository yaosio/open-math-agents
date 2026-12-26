"""The previously conservative halo audit rejected every conflict.
A universally ambiguous private orbit is excluded from the private
root network; it can instead be assigned ANY consistent palette color.
We prove two normalized rare repairs with different constant gaps for
ALL pump parameters, not just a conflict at the base word. This enables
exceptional uniform sources to cross the exact exceptional subsystem.
"""
from residual_halo import *
from force_to_private import private_same
from verify_force_to_private import same
from affine_orbit_conflict import gap,signature
from symbolic_attach_sorted import source_forall
from symbolic_pump_multi import audit as exact_audit
from compact_pump_contacts import compact_orient
from collections import defaultdict,Counter

@lru_cache(maxsize=120000)
def ambiguity(S):
 S=coalesce(S);d=len(S[0][2]);Z=(0,)*d;N=sum(l for a,l,P in S);NN=tuple(sum(P[j]for a,l,P in S)for j in range(d));r=0;R=Z;W={}
 for i,(a,l,P)in enumerate(S):
  r+=l;R=tuple(x+y for x,y in zip(R,P));cut=r-1
  if any(x==a for x,l,P in S[i+1:])or any(x==(a-1)%5 for x,l,P in S[:i]):continue
  T=[(a,1,Z)]+list(S[i+1:])+[((x+1)%5,l,P)for x,l,P in S[:i]]
  if l>1:T.append(((a+1)%5,l-1,P))
  elif any(P):continue
  for q in range(5):
   if any((x+q*y)%5 for x,y in zip(R,NN)):continue
   V=tuple(((x+q)%5,l,P)for x,l,P in T);w,Q=expand_base(V)
   if source_forall(w,Q):
    assert same(S,V);W[gap(V)]=V
    if len(W)>=2:return tuple(W.values())
 return None
@lru_cache(maxsize=150000)
def permitted(S):
 x=exact_audit(S)
 if x[0]:return x
 a=ambiguity(S)
 return (True,a) if a else x

def run(n,cap,limit):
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
 for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json'):
  for H in json.load(open(f)):
   for v in H[1::2]if 'canonical' in f else H[1:-1]:assert P.add(cv(v))
 C=Counter();A=[];U=[];t=monotonic()
 for kind,f in [('nohead','nohead-symbolic-halo-private-unresolved.json'),('collision','collision-source-exception-residue-private-unresolved.json')]:
  S={cv(s)for s in json.load(open(f))};S={v for s in S for v in split_min(s,17)if sum(l for a,l,P in v)>=17}
  # Round robin across nonzero signatures, highest-dimension cases first.
  G=defaultdict(list)
  for s in sorted(S,key=lambda s:(-len(s[0][2]),sum(l for a,l,P in s),s)):G[signature(s)[0]].append(s)
  L=[g[i]for i in range(max(map(len,G.values()),default=0))for g in G.values()if i<len(g)]
  print(kind,len(L),'signatures',len(G),'pilot',cap,flush=True)
  for j,s in enumerate(L[:cap]):
   found=None
   Vset={coalesce(v)for v in orientations(s)if gap(v)==0};Vset.discard(s)
   starts=[s]+sorted(Vset,key=halo_score,reverse=True)[:4]
   for V in starts:
    H=SH.search_halo(V,P,limit)
    if H is not None:found=[s]+H;break
   if found:
    A.append((kind,found));C[kind,'proved']+=1
    if any(ambiguity(v) is not None and not exact_audit(v)[0]for v in found[2:-1]):C[kind,'uses ambiguity']+=1
   else:U.append((kind,s));C[kind,'unresolved']+=1
   if j%10==0:print(kind,j,C,'sec',round(monotonic()-t,3),flush=True)
 print(n,'AMBIGUOUS HALO',C,'sec',round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'ambiguous-halo-attached-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'ambiguous-halo-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
