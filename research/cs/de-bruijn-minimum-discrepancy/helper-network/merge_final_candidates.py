"""Combine independently discovered final source routes in a verified
acyclic palette. Agent formula paths first; partial prior final search
and forced-bridge routes afterward. An endpoint relying on a rejected
route is only accepted if another earlier connected family covers it.
"""
from final_collision_repair import *
from verify_halo_paths import edit,endpoint
from pathlib import Path

def merge(n):
 P,C,J=seed(n);B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    T=cv(T)
    if tuple(z)!=(1,)*5:I[signature(T)[0]].append(T)
 @lru_cache(maxsize=200000)
 def block(S):return might_core(S)or may_collide(S,PROMO)or any(may_collide(S,T)for T in I[signature(S)[0]])
 for q in json.load(open('collision-source-exception-residue-private-attached.json')):
  if not block(cv(q[2])):J.add(cv(q[0]))
 for s,h in json.load(open('collision-source-exception-residue-attached.json')):
  if not block(cv(h)):J.add(cv(s))
 A=[];C0=Counter();t=monotonic()
 def route_record(kind,p,hit):
  S,T,*W=map(cv,p)
  if active_core(S,n)or J.find(S)is not None:C0[kind,'covered']+=1;return
  assert same(S,T)and gap(S)==gap(T)==0 and not free(full(S));local=Palette();st=T;ok=True
  for V in W[:-1]:
   if not edit(st,V):ok=False;break
   if not permitted(V)[0]or block(V)or P.conflict(V)is not None or not local.add(V):ok=False;break
   st=V
  H=W[-1]
  if not same(st,H)or gap(st)!=gap(H)or block(H):ok=False
  endpoint_hit=C.find(H,True)
  if endpoint_hit is None and not ((source_forall(*expand_base(H))and exact_audit(H)[0])or endpoint(H)):ok=False
  if ok:
   for V in W[:-1]:assert P.add(V);C.add(V,True)
   J.add(S);A.append(['route',kind,p,endpoint_hit]);C0[kind,'verified']+=1
  else:C0[kind,'conflict']+=1
 def bridge_record(q):
  S,T,V,W,hit=map(cv,q)
  if active_core(S,n)or J.find(S)is not None:C0['bridge','covered']+=1;return
  if not (same(S,T)and gap(S)==gap(T)==gap(W)==0 and edit(T,V)and edit(V,W)and permitted(V)[0]and not block(V)and not block(W)and P.conflict(V)is None and not free(full(W))):C0['bridge','conflict']+=1;return
  h=J.find(W)
  if h is None:C0['bridge','lost endpoint']+=1;return
  assert contains(W,h);assert P.add(V);C.add(V,True);J.add(S);A.append(['bridge','forced',q,h]);C0['bridge','verified']+=1
 for tag,k in [('agent_collision_tail',n),('collision-final',7)]:
  f=f'{tag}-attached-{k}.json'
  if Path(f).exists():
   for p,hit in json.load(open(f)):route_record(tag,p,hit)
 f='forced-bridge-attached-7.json'
 if Path(f).exists():
  for q in json.load(open(f)):bridge_record(q)
 # Reoriented two-edit witnesses have explicit same-gap phase changes.
 def phase_record(kind,p):
  S,T,V,R,W,E=map(cv,p[:6])
  if active_core(S,n)or J.find(S)is not None:C0[kind,'covered']+=1;return
  assert same(S,T)and gap(S)==gap(T)==0 and not free(full(S));assert same(V,R)and gap(V)==gap(R)and same(W,E)and gap(W)==gap(E)
  if not edit(T,V)or (not same(R,W)and not edit(R,W)):C0[kind,'edit conflict']+=1;return
  # If R/W have the same orbit with a different gap, the edit is
  # still required; a same-gap identical orbit can be a zero step.
  if same(R,W)and gap(R)!=gap(W)and not edit(R,W):C0[kind,'edit conflict']+=1;return
  local=Palette();ok=True
  for H in (V,W):
   if block(H)or not permitted(H)[0]or P.conflict(H)is not None or not local.add(H):ok=False
  if block(E):ok=False
  h=C.find(E,True)
  if h is None and not ((source_forall(*expand_base(E))and exact_audit(E)[0])or endpoint(E)):ok=False
  if ok:
   for H in (V,W):assert P.add(H);C.add(H,True)
   J.add(S);A.append(['phase',kind,p,h]);C0[kind,'verified']+=1
  else:C0[kind,'conflict']+=1
 for tag in ('agent_special_collision','agent_four_run'):
  for k in (n,7)if n!=7 else (7,):
   f=f'{tag}-attached-{k}.json'
   if Path(f).exists():
    for p,hit in json.load(open(f)):route_record(tag,p,hit)
 for f,kind in [('targeted-pair-attached-7.json','targeted-pair'),('agent-mixed-collision-witnesses-7.json','agent-mixed'),('agent-base5-last-four.json','agent-base5')]:
  if Path(f).exists():
   for z in json.load(open(f)):
    p=z[1]if kind in ('agent-mixed','agent-base5')else z
    phase_record(kind,p)
 S=[cv(s)for s in json.load(open(f'global-collision-unresolved-{n}.json'))];U=[]
 def covered(s):return active_core(s,n)or J.find(s)is not None
 for s in S:
  if covered(s):continue
  R=[x for x in split_low(s)if not covered(x)];U.extend(R)
 print(n,'FINAL CANDIDATE MERGE',C0,'remaining distinct',len(set(U)),'sec',round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'final-candidates-verified-{n}.json','w'),separators=(',',':'));json.dump(sorted(set(U)),open(f'final-candidates-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':merge(int(sys.argv[1]))
