"""Cubic sorted endpoints and quartic compatible-colour predecessor
catalogue. Same-voltage helper collisions need not be excluded."""
import time,itertools,sys,json,os
from collections import Counter,defaultdict
from pathlib import Path
from quartic_roots import prev,make,key,free,word_source,normalized_nohead
from global_sorted_patterns import patterns
from quartic_roots import sorted_candidates as both_signs
def extra_color(N):
 # A deliberately promoted conflict helper. Treat its canonical
 # owner as exceptional and give this orbit a selected new gap.
 raw=os.environ.get('DB_EXTRA_BLOCK_SUFFIX','')
 out={}
 for term in raw.split(','):
  if not term:continue
  suf,g=term.split(':');assert len(suf)<=N
  out[tuple(map(int,'0'*(N-len(suf))+suf))]=int(g)%5
 return out
def amb_by_color(N,pats):
 # All oriented collisions. Shared orbit with unanimous gap is safe.
 by=defaultdict(set);src=defaultdict(set)
 for pat in pats:
  for h,g,f,v in make(pat,N,oriented=True):
   k=key(h);by[k].update((h,g));src[k].update((key(f),key(v)))
 bad={k for k,H in by.items()if len({(sum(h)-N)%5 for h in H})>1}
 H={h for k in bad for h in by[k]};E={s for k in bad for s in src[k]}
 for d,g in extra_color(N).items():
  w=[0]
  for a in d[1:]:w.append((w[-1]-a)%5)
  w=tuple(w)
  for r in range(N):
   v=w[r:]+tuple((a+1)%5 for a in w[:r])
   if v[0]in v[1:]:continue
   for q in range(5):
    u=tuple((a+q)%5 for a in v);W=word_source(u)
    if W is not None:H.add(u);E.add(key(tuple(x%5 for x in W)))
  bad.add(d)
 return H,E,bad
def global_candidates(pat,N):
 I,A,b,S,U,tok,domains,dim=pat
 marks=list(tok);M=N-1-len(marks);target=N-A-sum(marks)
 if M<0:return
 slots=[(i,a)for i,D in enumerate(domains)for a in D];V=[a for _,a in slots]
 if any(a<1 for a in V)and any(a>1 for a in V):
  # All tail run slots are unbounded; two independent equations.
  yield from both_signs(pat,N);return
 # Only one-sided deviations: non-mean-one counts bounded by the
 # fixed deviation contributed by the head and marked letters.
 B=[i for i,a in enumerate(V)if a!=1];F=[i for i,a in enumerate(V)if a==1]
 debt=target-M
 if B:
  sg=1 if V[B[0]]>1 else -1;debt*=sg
 else:sg=1
 if debt<0 or (not B and debt):return
 X=[0]*len(V)
 def zero(r,rest):
  if r==len(F):
   if rest==0:yield X[:]
   return
  if r+1==len(F):
   X[F[r]]=rest;yield X[:];return
  for x in range(rest+1):
   X[F[r]]=x;yield from zero(r+1,rest-x)
 def bounded(r,rest,need):
  if r==len(B):
   if need==0:yield from zero(0,rest)
   return
  i=B[r];q=abs(V[i]-1)
  for x in range(min(rest,need//q)+1):
   X[i]=x;yield from bounded(r+1,rest-x,need-q*x)
 assert max(0,len(F)-1)==dim
 for x in bounded(0,M,debt):
  blocks=[[]for _ in domains]
  for (i,a),n in zip(slots,x):blocks[i].extend([a]*n)
  T=[]
  for i,D in enumerate(blocks):
   T.extend(D)
   if i<len(tok):T.append(tok[i])
  if set(T)!=set(S)or {a for a,c in Counter(T).items()if c==1}!=set(U):continue
  H=(b,)+tuple(a%5 for a in T)
  if word_source(H)is not None:yield H
def go_uncached(N,pa,pb):
 st=time.monotonic()
 amb,sources,ambkeys=amb_by_color(N,pa)
 print(N,'inconsistent orientations',len(amb),'orbit keys',len(ambkeys),'source keys',len(sources),'sec',round(time.monotonic()-st,3),flush=True)
 sortedH={h for pat in pb for h in global_candidates(pat,N)}
 priv={h for h in sortedH if key(h)not in ambkeys};sortedK={key(h)for h in priv}
 print(N,'sorted roots',len(sortedK),'oriented',len(priv),'sec',round(time.monotonic()-st,3),flush=True)
 near=set()
 for h in amb:
  b=h[0]
  for i in range(1,N):
   for a in range(5):
    if a in (h[i],b):continue
    u=h[:i]+(a,)+h[i+1:]
    if u in near or u in amb:continue
    if word_source(u)is not None:near.add(u)
 near={h for h in near if key(h)not in ambkeys};nearK={key(h)for h in near}
 exc=normalized_nohead(N)|sources
 print(N,'near roots',len(nearK),'combined',len(sortedK|nearK),'exceptions',len(exc),'sec',round(time.monotonic()-st,3),flush=True)
 return ambkeys,sortedK|nearK,exc,priv|near
def go(N,pa,pb):
 # Optional local cache across repeated exact construction stages.
 # Standalone certificate verifier leaves it off and regenerates.
 if os.environ.get('DB_CACHE_ROOTS')!='1':return go_uncached(N,pa,pb)
 import pickle,hashlib
 tag=hashlib.sha256((str(N)+repr(extra_color(N))+repr(pa)+repr(pb)+Path(__file__).read_text()).encode()).hexdigest()[:16]
 f=Path(f'local-root-cache-{N}-{tag}.pkl')
 t=time.monotonic()
 if f.exists():
  out=pickle.load(open(f,'rb'));print(N,'loaded exact local root cache',list(map(len,out)),'sec',round(time.monotonic()-t,3),flush=True);return out
 out=go_uncached(N,pa,pb)
 with open(f,'wb')as g:pickle.dump(out,g,protocol=5)
 print(N,'saved root cache',f.stat().st_size,'bytes',flush=True)
 return out
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):go(n,pa,pb)
