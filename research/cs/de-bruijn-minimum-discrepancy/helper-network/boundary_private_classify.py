from symbolic_halo_paths import *
from exception_residue_rotate import residue_split
from symbolic_core_catalogue import match_template
from nonstar_boundary_symbolic import isstar
def private_any(S):
 S=coalesce(S);d=len(S[0][2]);Z=(0,)*d
 for i,(a,l,P)in enumerate(S):
  if any(x==a for x,l,P in S[i+1:])or any(x==(a-1)%5 for x,l,P in S[:i]):continue
  T=[(a,1,Z)]+list(S[i+1:])+[((x+1)%5,l,P)for x,l,P in S[:i]]
  if l>1:T.append(((a+1)%5,l-1,P))
  elif any(P):continue
  for q in range(5):
   V=tuple(((x+q)%5,l,P)for x,l,P in T);w,Q=expand_base(V)
   if source_forall(w,Q)and reserve_audit(V)[0]:return V
 return None
def decide(S,bridges):
 if any(match_template(S,T)for T in bridges):return 'already bridge'
 if private_any(S)is not None:return 'private root'
 for V,g,G in U_rotations(S):
  w,P=expand_base(V);H=tuple((a,1,p)for a,p in zip(w,P))
  if good(w)and canon_ok(H):return 'hub'
 return None
def solve():
 B=json.load(open('base-nonstar-uniform.json'));A=json.load(open('nonstar-boundary-symbolic.json'));t=monotonic()
 for n,L in A.items():
  bridges=[tuple((a,l,tuple(P))for a,l,P in T)for i,e in B[n]for T,z in e[-1]if not isstar(tuple(z))]
  C=Counter();U=[]
  for s in L:
   S=tuple((a,l,tuple(P))for a,l,P in s);r=decide(S,bridges)
   if r:C[r]+=1;continue
   for V in residue_split(S):
    r=decide(V,bridges);C[r or 'unresolved']+=1
    if r is None:U.append(V)
  print(n,C,'sec',round(monotonic()-t,3))
  json.dump(U,open(f'boundary-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':solve()
