from final_collision_repair import *
from verify_halo_paths import edit,endpoint
from functools import lru_cache
from time import monotonic
P,C,J=seed(7)
B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
for pair in B.values():
 for i,e in pair:
  for T,z in e[-1]:
   T=cv(T)
   if tuple(z)!=(1,)*5:I[signature(T)[0]].append(T)
@lru_cache(maxsize=100000)
def block(S):
 return might_core(S) or may_collide(S,PROMO) or any(may_collide(S,T) for T in I[signature(S)[0]])
# Protect earlier accepted final-candidate routes.
for kind,tag,p,hit in json.load(open('final-candidates-verified-7.json')):
 S,T,*W=map(cv,p[:6] if kind=='phase' else p)
 for V in (W[0],W[2]) if kind=='phase' else W[:-1] if kind=='route' else W[:1]:
  assert P.add(V)
  C.add(V,True)
 J.add(S)
def key(S):return signature(S),gap(S)
@lru_cache(maxsize=100000)
def term(S):
 if block(S):return None
 h=private_same(S)
 if h is not None:return h
 if C.find(S,True) is not None:return S
 if exact_audit(S)[0]:
  h=SH.terminal(S)
  if h is not None and gap(h)==gap(S) and same(h,S):return h
 return None
def allow(S):return not block(S) and P.conflict(S) is None and permitted(S)[0] and SH.hub_compatible(S)
def oriented(S):
 return [S]+sorted(set(compact_orient(S))-{S})
def direct(S,prior=None,compact=False):
 seen=set()
 for T in oriented(S):
  assert gap(T)==gap(S) and same(T,S)
  for V in (compact_edit(T) if compact else edit_neighbors(T)):
   k=key(V)
   if k in seen:continue
   seen.add(k)
   if block(V) or P.conflict(V) is not None:continue
   if prior is not None and gap(prior)!=gap(V) and may_collide(prior,V):continue
   h=term(V)
   if h is not None:
    assert same(V,h) and gap(V)==gap(h) and edit(T,V)
    return [T,V,h]
 return None
def test(i,S,compact=False,cap=100):
 t=monotonic()
 candidates={}
 for T in oriented(S):
  for V in (compact_edit(T) if compact else edit_neighbors(T)):
   if key(V) in candidates:continue
   if allow(V):candidates[key(V)]=(T,V)
 print('index',i,'viable first',len(candidates),'seconds',monotonic()-t,flush=True)
 for j,(T,V) in enumerate(sorted(candidates.values(),key=lambda tv:halo_score(tv[1]),reverse=True)[:cap]):
  H=direct(V,prior=V,compact=compact)
  if H:
   W=[S,T,V]+H
   print('FOUND',i,W,'seconds',monotonic()-t,flush=True)
   assert edit(T,V) and same(S,T) and gap(S)==gap(T)
   assert P.add(V) and P.add(H[1]);C.add(V,True);C.add(H[1],True);J.add(S)
   return W
  if j%10==0: print('index',i,'tested',j,'seconds',monotonic()-t,flush=True)
 print('miss',i,'seconds',monotonic()-t,flush=True)
 return None
if __name__=='__main__':
 A=[]
 for i,S in enumerate(map(cv,json.load(open('final-candidates-unresolved-7.json')))):
  if signature(S)[0] not in [(1,4,2,2),(1,4,2,3,2,2)]:continue
  if J.find(S) is not None: print('reuse',i,flush=True);continue
  W=test(i,S,compact='compact' in sys.argv,cap=40)
  if W:
   A.append([i,W]);json.dump(A,open('agent-mixed-collision-witnesses-7.json','w'))
