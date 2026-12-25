"""Given two internally optimal block configurations, solve residual code problem."""
import sys,json,itertools,time,subprocess
from pathlib import Path
from region_clique_lp import bad,bound
from region_lp_branch import solve
z=json.load(open('safe-partition-latest.json'));B=z['old_blocks'];base={int(w,2)for w in Path('baseline-198.txt').read_text().split()}
C=[]
for i,b in enumerate(B):
 W=set(b['words']);r=b['alpha'];L=[base&W]
 for f in [f'boundary-block{i}/boundary-configs.txt',f'boundary-block{i}/configs-12.txt',f'configs-sat-{i}.txt']:
  if Path(f).exists():
   for a in Path(f).read_text().splitlines():
    Q=set(map(int,a.split()))
    if Q not in L:L.append(Q)
 assert all(len(Q)==r and Q<=W and all(not bad(x,y)for x,y in itertools.combinations(Q,2))for Q in L)
 C.append(L)
print('configs',list(map(len,C)),flush=True)
used=set().union(*(set(b['words'])for b in B));seen=set()
for i,A in enumerate(C[0]):
 for j,D in enumerate(C[1]):
  if any(bad(a,b)for a in A for b in D):print('incompatible',i,j,flush=True);continue
  F=A|D;R=sorted(x for x in range(2048)if x not in used and all(not bad(x,y)for y in F))
  if tuple(R)in seen:continue
  seen.add(tuple(R));target=199-len(F);seed=sum(1<<k for k,x in enumerate(R)if x in base)
  # Greedy independent completion gives a known feasible lower bound; selecting
  # any extra witness reaching target is enough.
  Q=set(R);Z=set(base)&Q
  Q={w for w in Q-Z if all(not bad(w,v)for v in Z)}
  while Q:
   x=min(Q,key=lambda v:sum(bad(v,w)for w in Q if w!=v));Z.add(x);Q={w for w in Q if not bad(w,x)}
  seed=sum(1<<k for k,x in enumerate(R)if x in Z)
  u,cert=bound(R);print('pair',i,j,'residual',len(R),'lower',len(Z),'upper',u,'target',target,flush=True)
  if u<target:continue
  if len(Z)>=target:S=Z
  else:
   status,k,mask,nodes,lp,sec=solve(R,seed,500,30);print('branch',status,k,nodes,lp,sec,flush=True)
   if k<target:continue
   S={R[k]for k in range(len(R))if mask>>k&1}
  W=F|S;assert len(W)>=199 and all(not bad(x,y)for x,y in itertools.combinations(W,2))
  Path('answer-boundary.txt').write_text(''.join(f'{x:011b}\n'for x in sorted(W)))
  print('FOUND',len(W),flush=True);raise SystemExit(0)
