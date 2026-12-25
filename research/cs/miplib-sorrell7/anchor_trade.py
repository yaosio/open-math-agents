"""Exact small removal neighborhood of an anchored pair of block configurations."""
import sys,json,itertools,time,collections
from pathlib import Path
from region_clique_lp import bad,bound
from region_lp_target import solve
K=int(sys.argv[1]);a0=int(sys.argv[2])if len(sys.argv)>2 else 0;a1=int(sys.argv[3])if len(sys.argv)>3 else 0
z=json.load(open('safe-partition-latest.json'));base={int(w,2)for w in Path('baseline-198.txt').read_text().split()};C=[]
for i,b in enumerate(z['old_blocks']):
 W=set(b['words']);L=[base&W]
 for f in [f'boundary-block{i}/boundary-configs.txt',f'boundary-block{i}/configs-12.txt']:
  for a in Path(f).read_text().splitlines():
   Q=set(map(int,a.split()))
   if Q not in L:L.append(Q)
 C.append(L)
F=sorted(C[0][a0]|C[1][a1]);assert len(F)==132 and all(not bad(x,y)for x,y in itertools.combinations(F,2))
A=set(F);block=collections.defaultdict(list);R=[];V=[]
for x in range(2048):
 if x in A:continue
 m=sum(1<<i for i,w in enumerate(F)if bad(x,w))
 if not m:R.append(x)
 elif m.bit_count()<=K:block[m].append(x);V.append((x,m))
u,cert=bound(R);assert u==66
baseR=set(R)&base
# Construct a feasible 66 residual code independently if baseline old choices differ.
if len(baseR)<66:
 P=set(R)-baseR;P={w for w in P if all(not bad(w,v)for v in baseR)}
 while P:
  x=min(P,key=lambda v:sum(bad(v,w)for w in P if w!=v));baseR.add(x);P={w for w in P if not bad(w,x)}
 if len(baseR)<66:
  seed=sum(1<<i for i,w in enumerate(R)if w in baseR);status,k,m,*_=solve(R,seed,400,20)
  baseR={R[i]for i in range(len(R))if m>>i&1}
assert len(baseR)==66
sup=set()
for i,(x,m)in enumerate(V):
 for y,n in V[:i]:
  if m&n and (m|n).bit_count()<=K and not bad(x,y):sup.add(m|n)
print('anchor',a0,a1,'K',K,'residual',len(R),'candidates',len(V),'supports',len(sup),flush=True)
Q=[0];seen={0};st=time.monotonic();tested=lp=unknown=0
def submasks(U):
 m=U
 while m:
  yield m;m=(m-1)&U
# independent subset of newly unlocked words must exceed the number removed.
def enough(W,k):
 if k<=0:return True
 if len(W)<k:return False
 while len(W)>=k:
  v=W[-1];W=W[:-1]
  if enough([w for w in W if not bad(v,w)],k-1):return True
 return False
for i,U in enumerate(Q):
 if i>2000000 or time.monotonic()-st>100:
  print('UNKNOWN cap',i,'of',len(Q),'LP',lp,'seconds',time.monotonic()-st,flush=True);break
 sz=U.bit_count()
 if sz:
  W=[w for m in submasks(U)for w in block.get(m,())]
  if len(W)>sz and enough(W,sz+1):
   tested+=1;Z=R+W;target=67+sz
   u,c=bound(Z);lp+=1
   if u>=target:
    seed=sum(1<<j for j,w in enumerate(Z)if w in baseR)
    # use greedy completion and bounded LP branch: needs reach target, not merely first gain.
    s,k,m,n,l,t=solve(Z,seed,250,7,target=target)
    if k>=target:
     out=[v for j,v in enumerate(F)if not U>>j&1]+[Z[j]for j in range(len(Z))if m>>j&1]
     assert len(out)>=199 and all(not bad(x,y)for x,y in itertools.combinations(out,2))
     Path('answer-anchor.txt').write_text(''.join(f'{x:011b}\n'for x in sorted(out)))
     print('FOUND',len(out),'mask',sz,'LP',lp,'seconds',time.monotonic()-st,flush=True);break
    if s!='EXACT':unknown+=1;print('UNRESOLVED',U,'target',target,'lower',k,'upper',u,'status',s,flush=True)
 if sz<K:
  for m in sup:
   n=m|U
   if n.bit_count()<=K and n not in seen:seen.add(n);Q.append(n)
 if i%10000==9999:print('masks',i+1,'of',len(Q),'LP',lp,'unknown',unknown,'seconds',time.monotonic()-st,flush=True)
else: print('EXACT' if not unknown else 'PARTIAL','masks',len(Q),'LP',lp,'unknown',unknown,'seconds',time.monotonic()-st,flush=True)
