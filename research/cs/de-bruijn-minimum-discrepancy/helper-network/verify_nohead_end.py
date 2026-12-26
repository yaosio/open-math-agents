"""Merge final targeted nohead paths and independently cover the
remaining input families by their actual short-run/promotion splits.
This is the last check after the earlier fullnohead-coverage pass.
"""
from verify_tail_pair import *
from affine_containment import Inclusion

def main(n):
 P=Palette();C=Inclusion();J=Inclusion();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    T=cv(T)
    if tuple(z)!=(1,)*5:I[signature(T)[0]].append(T)
 def block(S):return might_core(S)or may_collide(S,PROMO)or any(may_collide(S,T)for T in I[signature(S)[0]])
 def add(v):assert P.add(v);C.add(v,True)
 for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json'):
  if not Path(f).exists():continue
  for p in json.load(open(f)):
   if f.startswith('nohead'):J.add(cv(p[0]))
   for v in p[1::2]if 'canonical' in f else p[1:-1]:add(cv(v))
 for stem,k,p in json.load(open(f'merged-fullnohead-exception-attached-{n}.json')):
  J.add(cv(p[0]));
  for v in p[2:-1]:add(cv(v))
 assert P.add(PROMO);J.add(PROMO_SOURCE);J.add(PROMO_OWNER)
 for s,p,hit in json.load(open(f'promotion-attached-{n}.json')):
  for v in p[1:-1]:add(cv(v))
 for v in json.load(open(f'promotion-universal-path-{n}.json'))[1:]:add(cv(v))
 for p,hit in json.load(open(f'nohead-final-verified-{n}.json')):
  J.add(cv(p[0]));
  for v in p[2:-1]:add(cv(v))
 for tag in ('tail-pair','tail-pair-retry'):
  for s,h,v,p,hit in json.load(open(f'{tag}-attached-{n}.json')):
   J.add(cv(s));add(cv(h));add(cv(v));
   for X in p[1:-1]:add(cv(X))
  for s,h in json.load(open(f'{tag}-promotion-reuse-{n}.json')):assert contains(cv(s),PROMO_SOURCE);J.add(cv(s))
 K=Counter();A=[];U=[];t=monotonic()
 for p,hit in json.load(open(f'nohead-other-attached-{n}.json')):
  S,T,*W=map(cv,p);assert same(S,T)and gap(S)==gap(T)==0 and not free(full(S));ok=True;local=Palette();st=T
  for V in W[:-1]:
   assert edit(st,V)and permitted(V)[0]and not block(V)
   if P.conflict(V)is not None or not local.add(V):ok=False
   st=V
  H=W[-1];assert same(st,H)and gap(st)==gap(H)
  if C.find(H,True)is None and not ((source_forall(*expand_base(H))and exact_audit(H)[0])or endpoint(H)):ok=False
  if ok:
   for V in W[:-1]:add(V)
   J.add(S);A.append(p);K['other verified']+=1
  else:U.append(S);K['other conflict']+=1
 def covered(s):return all_core(s)or J.find(s)is not None
 def tail_split(s):
  if signature(s)[0]!=(1,4,4)or not any(s[-1][2]):return [s]
  j=next(i for i,x in enumerate(s[-1][2])if x)
  return [tuple((a,l,P[:j]+P[j+1:])for a,l,P in s),tuple((a,l+P[j],P)for a,l,P in s)]
 S={V for s in json.load(open(f'fullnohead-coverage-nohead-unresolved-{n}.json'))for V in split_short_runs(cv(s))};F=[]
 for s in S:
  if covered(s):K['final covered']+=1;continue
  R=tail_split(s);M=[v for v in R if not covered(v)]
  if M:F+=M;K['final unresolved']+=1
  else:K['tail split covered']+=1
 print(n,'NOHEAD END',K,'remaining distinct',len(set(F)),'sec',round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'nohead-other-globally-verified-{n}.json','w'),separators=(',',':'));json.dump(sorted(set(F)),open(f'nohead-end-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':main(int(sys.argv[1]))
