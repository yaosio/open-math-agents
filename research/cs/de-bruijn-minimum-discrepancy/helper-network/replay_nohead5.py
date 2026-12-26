"""Reuse completed base-7 nohead proofs in base-5, with exact color
compatibility and independent directed connectivity replay. The two
base-5 broad nohead conflicts were already rerouted together with three
collision families; account for them before checking residual coverage.
"""
from verify_nohead_end import *

def run():
 n=5;P=Palette();C=Inclusion();J=Inclusion();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    T=cv(T)
    if tuple(z)!=(1,)*5:I[signature(T)[0]].append(T)
 def block(S):return might_core(S)or may_collide(S,PROMO)or any(may_collide(S,T)for T in I[signature(S)[0]])
 def add(v):assert P.add(v);C.add(v,True)
 for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json','boundary-halo-attached-5.json','root-halo-attached-5.json','boundary-halo-retry-attached-5.json','root-halo-retry-attached-5.json','last-boundary-attached-5.json'):
  for p in json.load(open(f)):
   if f.startswith('nohead'):J.add(cv(p[0]))
   for v in p[1::2]if 'canonical' in f else p[1:-1]:add(cv(v))
 for stem,k,p in json.load(open('merged-fullnohead-exception-attached-5.json')):
  J.add(cv(p[0]));
  for v in p[2:-1]:add(cv(v))
 assert P.add(PROMO);J.add(PROMO_SOURCE);J.add(PROMO_OWNER)
 for s,p,hit in json.load(open('promotion-attached-5.json')):
  for v in p[1:-1]:add(cv(v))
 for v in json.load(open('promotion-universal-path-5.json'))[1:]:add(cv(v))
 for p,hit in json.load(open('broad-conflict-verified-5.json')):
  J.add(cv(p[0]));
  for v in p[2:-1]:add(cv(v))
 K=Counter();A=[];t=monotonic()
 def endok(H):return C.find(H,True)is not None or (source_forall(*expand_base(H))and exact_audit(H)[0])or endpoint(H)
 def replay(kind,s,T,W,prefix):
  if J.find(s)is not None:K[kind,'already covered']+=1;return True
  assert gap(s)==0 and not free(full(s));local=Palette();ok=True;new=list(prefix);st=T
  for v in W[:-1]:assert edit(st,v);new.append(v);st=v
  H=W[-1];assert same(st,H)and gap(st)==gap(H)
  if not endok(H):ok=False
  for v in new:
   assert permitted(v)[0]and not block(v)
   if P.conflict(v)is not None or not local.add(v):ok=False
  if ok:
   for v in new:add(v)
   J.add(s);K[kind,'verified']+=1;return True
  K[kind,'conflict']+=1;return False
 for p,hit in json.load(open('nohead-final-verified-7.json')):
  S,T,*W=map(cv,p);assert same(S,T)and gap(S)==gap(T)
  if replay('final',S,T,W,[]):A.append(['regular',p])
 for tag in ('tail-pair','tail-pair-retry'):
  for s,h,v,p,hit in json.load(open(f'{tag}-attached-7.json')):
   S,H,V=map(cv,(s,h,v));T,*W=map(cv,p);assert edit(S,H)and edit(H,V)and same(V,T)and gap(V)==gap(T)
   if replay(tag,S,T,W,[H,V]):A.append(['tail',[s,h,v,p,hit]])
  for s,h in json.load(open(f'{tag}-promotion-reuse-7.json')):assert contains(cv(s),PROMO_SOURCE);J.add(cv(s))
 for p in json.load(open('nohead-other-globally-verified-7.json')):
  S,T,*W=map(cv,p);assert same(S,T)and gap(S)==gap(T)
  if replay('other',S,T,W,[]):A.append(['regular',p])
 # Also try the direct deterministic four-run paths if needed.
 for p in json.load(open('four-run-attached-7.json')):
  S,H,V,W,X,Y=map(cv,p);assert edit(S,H)and same(H,V)and gap(H)==gap(V)and edit(V,W)and edit(W,X)and edit(X,Y)
  if replay('explicit',S,V,[W,X,Y,Y],[H,V]):A.append(['explicit',p])
 # Some residual inputs from base5 are broad only because the donor
 # path was not in the earlier merged palette. Apply the same exact
 # recursive short-run/targeted split using newly verified sources.
 def covered(s):return all_core(s)or J.find(s)is not None
 def tail_split(s):
  if signature(s)[0]!=(1,4,4)or not any(s[-1][2]):return [s]
  j=next(i for i,x in enumerate(s[-1][2])if x)
  return [tuple((a,l,P[:j]+P[j+1:])for a,l,P in s),tuple((a,l+P[j],P)for a,l,P in s)]
 S={V for s in json.load(open('fullnohead-coverage-nohead-unresolved-5.json'))for V in split_short_runs(cv(s))};U=[]
 for s in S:
  if covered(s):K['covered']+=1;continue
  F=[x for x in tail_split(s)if not covered(x)]
  if F:U.extend(F);K['unresolved']+=1
  else:K['tail split covered']+=1
 print('BASE5 NOHEAD REPLAY',K,'remaining distinct',len(set(U)),'sec',round(monotonic()-t,3),flush=True)
 json.dump(A,open('nohead-donor-verified-5.json','w'),separators=(',',':'));json.dump(sorted(set(U)),open('nohead-end-unresolved-5.json','w'),separators=(',',':'))
if __name__=='__main__':run()
