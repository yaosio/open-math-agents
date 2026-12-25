"""Absorb many outsiders using disjoint/unique savings in one rational cover."""
import json,sys,itertools,random,time
from pathlib import Path
from region_clique_lp import bad,bound,ids
src,dst=sys.argv[1:3];d=json.load(open(src));B=d['old_blocks'];G=d.get('groups')or[{'words':b,'alpha':1}for b in d['clique_groups']]
V={x for b in B+G for x in b['words']};st=time.monotonic();proof=[];rng=random.Random(5591)
for step in range(12):
 R=set(range(2048))-V;best=[]
 for bi,b in enumerate(B):
  W=b['words'];r=b['alpha'];_,c=bound(W)
  if c is None:continue
  val,scale,C,weights=c;delta=val-r*scale
  C,weights=zip(*[(m,w)for m,w in zip(C,weights)if w])
  def wt(m):return sum(weights[i]for i in ids(m))
  S={}
  for x in R:
   D=sum(1<<i for i,w in enumerate(W)if bad(x,w))
   E=sum(1<<j for j,m in enumerate(C)if not(m&~D))
   if wt(E)>delta:S[x]=E
  def unique_ok(A):
   for x in A:
    overlap=0
    for y in A:
     if x!=y and not bad(x,y):overlap|=S[y]
    if wt(S[x]&~overlap)<scale:return False
   return True
  local=[]
  for trial in range(120):
   P=list(S);rng.shuffle(P);P.sort(key=lambda x:(wt(S[x])//100000 if trial%2 else 0),reverse=True)
   A=[]
   for x in P:
    if unique_ok(A+[x]):A.append(x)
   if len(A)>len(local):local=A
  print('block',bi,'size',len(W),'individual',len(S),'safe pool',len(local),'sec',time.monotonic()-st,flush=True)
  if len(local)>len(best):best=local;chosen=(bi,C,weights,{x:S[x]for x in local},val,r)
 if not best:break
 bi,C,weights,S,val,r=chosen;W=B[bi]['words']
 # Given any compatible nonempty X, first word saves >delta, each further
 # word saves >=1e6 in clique weights not saved by any other compatible pool word.
 for x in best:
  D=sum(1<<i for i,w in enumerate(W)if bad(x,w))
  assert all(not(C[j]&~D)for j in ids(S[x]))
  assert sum(weights[j]for j in ids(S[x]))>val-r*1000000
  overlap=0
  for y in best:
   if x!=y and not bad(x,y):overlap|=S[y]
  assert sum(weights[j]for j in ids(S[x]&~overlap))>=1000000
 proof.append({'block':bi,'prior_size':len(W),'alpha':r,'added':best,'cover':[(str(m),w)for m,w in zip(C,weights)],'savings':{str(x):str(s)for x,s in S.items()}})
 W+=best;V.update(best);d['union_size']=len(V)
 Path(dst).write_text(json.dumps(d,indent=2));Path(dst+'.proof.json').write_text(json.dumps(proof))
 print('EXPANDED',len(V),'added',len(best),flush=True)
