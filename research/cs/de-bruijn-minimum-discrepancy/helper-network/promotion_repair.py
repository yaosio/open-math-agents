"""One symbolic promotion for the persistent source suffix 41004.
Reserve the 43304 helper at gap 3 instead of its old private gap 1;
attach the displaced owner and every possible private predecessor of
that promoted orbit. No ordinary sorting argument may cross the
promoted orbit, so these predecessors are new terminal roots.
"""
from connected_reuse_search import *
from near_symbolic_bases import edit_families,supports,normalized
from symbolic_pump_multi import nonneg_equation, dot,add,mul,sumcol
from verify_sorted_symbolic import expansions
from attach_exceptions import key,word_source
from pathlib import Path
H=((0,1,(0,)),(1,13,(1,)),(2,1,(0,)),(4,1,(0,)),(1,1,(0,)))
Hprivate=((3,1,(0,)),(0,2,(0,)),(1,13,(1,)),(2,1,(0,)))
S1=((0,1,(0,)),(1,13,(1,)),(2,1,(0,)),(1,2,(0,)))
S2=((2,1,(0,)),(0,2,(0,)),(1,13,(1,)),(2,1,(0,)))
def unique_private():
 # Enumerate every possible rare cut and integer lift; use exact affine
 # feasibility to rule out parameter-specific additional orientations.
 S=H;d=1;N=sum(l for a,l,P in S);NN=(1,);Z=(0,);R=[]
 for i,(x,l,P)in enumerate(S):
  T=list(S[i+1:])+[((y+1)%5,c,Q)for y,c,Q in S[:i]]+[((x+1)%5,l-1,P)]
  assert all(c or not any(Q)for y,c,Q in T)
  T=[(y,c,Q)for y,c,Q in T if c]
  if any(y==x for y,c,Q in T):continue
  for q in range(5):
   h=(x+q)%5
   for I in(-1,0):
    L={a%5:a for a in range(I,I+4)}
    if any((y+q)%5 not in L for y,c,Q in T):continue
    V=[(L[(y+q)%5],c,Q)for y,c,Q in T];A0=N-sum(y*c for y,c,Q in V);C=add(NN,mul(sumcol((mul(Q,y)for y,c,Q in V),Z),-1))
    for A in range(I,I+4):
     if A%5==h:continue
     W=(A,)+tuple(y for y,c,Q in V)
     if I in W and I+3 in W and W.index(I+3)<len(W)-1-W[::-1].index(I):continue
     if free(tuple(y%5 for y in W)):continue
     if nonneg_equation(C,A-A0):
      X=coalesce(((h,1,Z),)+tuple((v%5,c,Q)for v,c,Q in V));assert X==Hprivate and A==2 and A0==A and not any(C),(X,A,C)
      R.append(X)
 assert R;print('unique promoted private orientation, all parameters',len(R),flush=True)

def near():
 Q=set()
 for T in edit_families(list(Hprivate)):
  for V in supports(T):Q.update(normalized(V))
 # Independent finite census of exact preceding private words.
 for N in (17,20,25,30):
  h=tuple(a for a,l,P in Hprivate for _ in range(l+P[0]*(N-17)));old=set()
  for i in range(1,N):
   for b in range(5):
    if b in (h[0],h[i]):continue
    v=h[:i]+(b,)+h[i+1:]
    if word_source(v)is not None:old.add(v)
  new={w for s in Q for w in expansions(s,N)}
  assert old==new,(N,len(old),len(new))
 print('promotion-near root families',len(Q),'exact finite census verified',flush=True)
 return Q

def solve(n,limit):
 unique_private();Q=near();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 @lru_cache(maxsize=150000)
 def blocked(S):return might_core(S)or may_collide(S,H)or any(may_collide(S,T)for T in I[signature(S)[0]])
 P=Palette();C=Inclusion()
 files=['nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json']
 for f in files:
  if not Path(f).exists():continue
  for p in json.load(open(f)):
   for v in p[1::2]if 'canonical' in f else p[1:-1]:
    V=cv(v);assert not may_collide(V,H);assert P.add(V);C.add(V,True)
 # Protect the colors in the newer selected exception paths, but don't
 # use them as terminals until the new predecessor roots are closed.
 for stem,k,p in json.load(open(f'merged-exception-attached-{n}.json')):
  for v in p[2:-1]:
   V=cv(v);assert not may_collide(V,H);assert P.add(V)
 assert P.add(H)
 orig_terminal=SH.terminal;orig_compatible=SH.hub_compatible
 def terminal(S):
  if blocked(S):return None
  if C.find(S,True)is not None:return S
  return orig_terminal(S)
 SH.terminal=terminal;SH.hub_compatible=lambda S:not blocked(S)and orig_compatible(S)
 # No ambiguity exception is needed for this isolated hub connection.
 A=[];U=[];t=monotonic()
 def connect(S,forced=False):
  for V in [S]+sorted(set(compact_orient(S))-{S},key=halo_score,reverse=True)[:8]:
   p=SH.search_halo(V,P,limit)
   if p:
    hit=C.find(p[-1],True);A.append([S,p,hit]);
    for z in p[1:-1]:C.add(z,True)
    return True
  U.append(S);return False
 # Cover promoted H and displaced S2 on residue classes, then roots.
 for s in (H,S2):
  for V in residue_split(s):print('promotion/owner',gap(V),sum(l for a,l,P in V),connect(V),'sec',round(monotonic()-t,3),flush=True)
 for j,s in enumerate(sorted(Q,key=lambda s:(len(s[0][2]),sum(l for a,l,P in s),s))):
  if not connect(s):
   U.pop()
   for V in residue_split(s):connect(V)
  print('near',j,len(Q),'paths',len(A),'unresolved',len(U),'sec',round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'promotion-attached-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'promotion-unresolved-{n}.json','w'),separators=(',',':'));print('PROMOTION',n,len(A),len(U),round(monotonic()-t,3),flush=True)
if __name__=='__main__':solve(int(sys.argv[1]),int(sys.argv[2]))
