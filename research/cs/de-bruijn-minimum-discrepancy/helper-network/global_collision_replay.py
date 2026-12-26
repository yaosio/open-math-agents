"""Final merged exceptional-source coverage. Protect the complete
nohead/promotion palette first, then replay the chronological collision
prefix and independent shards in order. Verify both core variants,
including exact same-gap endpoint inclusion. Conflicts are explicit
unresolved obligations; no later route may rely on a rejected path.
Then regenerate ALL original collision source families and cover each
by the same overlapping cones, residue and short-run partitions.
"""
from verify_connected_reuse import *
from replay_nohead5 import *
from symbolic_core_catalogue import BASE,HALF,match_template
from math import gcd
from functools import reduce

def active_core(S,n):
 # Only the two relevant order classes matter for this repeating core.
 N=sum(l for a,l,P in S);NN=[sum(P[j]for a,l,P in S)for j in range(len(S[0][2]))];g=reduce(gcd,NN,4)
 R={r for r in ({0,1}if n==5 else {2,3})if (r-N)%g==0}
 if not R:return True
 if signature(S)[0]==(2,2):return True
 if any(match_template(S,T)for T in BASE[n]):return True
 if all(r%2==0 for r in R)and match_template(S,HALF,2):return True
 return all_core(S)

def replay(n,*tags):
 t=monotonic();P=Palette();C=Inclusion();J=Inclusion();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    T=cv(T)
    if tuple(z)!=(1,)*5:I[signature(T)[0]].append(T)
 @lru_cache(maxsize=200000)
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
 if n==7:
  for p,hit in json.load(open('nohead-final-verified-7.json')):J.add(cv(p[0]));[add(cv(v))for v in p[2:-1]]
  for tag in ('tail-pair','tail-pair-retry'):
   for s,h,v,p,hit in json.load(open(f'{tag}-attached-7.json')):J.add(cv(s));[add(cv(x))for x in [h,v]+p[1:-1]]
   for s,h in json.load(open(f'{tag}-promotion-reuse-7.json')):assert contains(cv(s),PROMO_SOURCE);J.add(cv(s))
  for p in json.load(open('nohead-other-globally-verified-7.json')):J.add(cv(p[0]));[add(cv(v))for v in p[2:-1]]
 else:
  for p,hit in json.load(open('broad-conflict-verified-5.json')):J.add(cv(p[0]));[add(cv(v))for v in p[2:-1]]
  for kind,p in json.load(open('nohead-donor-verified-5.json')):
   if kind=='regular':J.add(cv(p[0]));[add(cv(v))for v in p[2:-1]]
   elif kind=='tail':s,h,v,W,hit=p;J.add(cv(s));[add(cv(x))for x in [h,v]+W[1:-1]]
   elif kind=='explicit':J.add(cv(p[0]));[add(cv(x))for x in p[1:]]
   else:raise ValueError(kind)
 for q in json.load(open('collision-source-exception-residue-private-attached.json')):
  if not block(cv(q[2])):J.add(cv(q[0]))
 for s,h in json.load(open('collision-source-exception-residue-attached.json')):
  if not block(cv(h)):J.add(cv(s))
 K=Counter();A=[];F=[]
 for tag in tags:
  f=f'{tag}-attached-7.json'
  if not Path(f).exists():continue
  L=json.load(open(f));cnt=Counter()
  for j,(p,hit) in enumerate(L):
   S,T,*W=map(cv,p);assert same(S,T)and gap(S)==gap(T)==0 and not free(full(S))
   if active_core(S,n)or J.find(S)is not None:cnt['already covered']+=1;continue
   ok=True;local=Palette();st=T
   for V in W[:-1]:
    assert edit(st,V)and not block(V)and permitted(V)[0],(tag,j,st,V)
    if P.conflict(V)is not None or not local.add(V):ok=False
    st=V
   H=W[-1];assert same(st,H)and gap(st)==gap(H)and not block(H)
   if hit is not None:assert contains(H,cv(hit))and gap(H)==gap(cv(hit))
   actual_hit=C.find(H,True)
   if actual_hit is None and not ((source_forall(*expand_base(H))and exact_audit(H)[0])or endpoint(H)):ok=False;cnt['lost endpoint']+=1
   if ok:
    for V in W[:-1]:add(V)
    J.add(S);A.append([tag,p,actual_hit]);cnt['verified']+=1
   else:F.append(S);cnt['conflict']+=1
  K.update(cnt);print(n,tag,len(L),cnt,'sec',round(monotonic()-t,3),flush=True)
 # Coverage reconstruction from every original exceptional source.
 @lru_cache(maxsize=250000)
 def covered(S):return active_core(S,n)or J.find(S)is not None
 U=[];C0=Counter()
 for j,S in enumerate(map(cv,json.load(open('collision-source-symbolic-bases.json')))):
  if covered(S):C0['whole known']+=1;continue
  misses=[]
  for V in cover(S):
   if covered(V):C0['cone known']+=1;continue
   for W in cover(V):
    if covered(W):C0['subcone known']+=1;continue
    for R in residue_split(W):
     if covered(R):C0['residue known']+=1;continue
     for X in split_short_runs(R):
      if covered(X):C0['short split known']+=1
      else:misses.append(X)
  if misses:U.extend(misses);C0['source unresolved']+=1
  else:C0['source covered']+=1
  if j%200==0:print(n,'cover',j,C0,'sec',round(monotonic()-t,3),flush=True)
 print(n,'GLOBAL COLLISION',K,C0,'remaining distinct',len(set(U)),'sec',round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'global-collision-verified-{n}.json','w'),separators=(',',':'));json.dump(sorted(set(U)),open(f'global-collision-unresolved-{n}.json','w'),separators=(',',':'));json.dump(F,open(f'global-collision-conflict-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':replay(int(sys.argv[1]),*sys.argv[2:])
