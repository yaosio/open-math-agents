# Exact necessary mean moments for a 43-code with 21 near-pairs and one singleton,
# agreement coordinates may repeat. No assumption of distinct coordinates.
from collections import Counter
from math import comb
states={(0,0,0):0}
for _ in range(21):
 out={}
 for (O,U,W),cost in states.items():
  for d in range(-(21-cost),22-cost):
   x=1 if d%2 else -1;u=d*x;w=d*d+u
   if W+w>42:continue
   k=(O+d%2,U+u,W+w);c=cost+abs(d)
   if c<out.get(k,22):out[k]=c
 states=out
surv=[];counts=Counter();raw=Counter()
for (O,U,W),cost in states.items():
 if cost%2!=1 or U%2!=1 or W%2:continue
 T=(21-U)//2;S=336-W//2;Q=756-W//2;L=2*Q-S-1155;assert L==21-W//2
 if not(0<=T<=21 and 0<=L<=21):continue
 raw[O]+=1
 if S%2 and S>315 and 2*L<S-315:continue
 if S==336 and L<3:continue
 p1=231-W//2;val=39130+72*p1-1880*21
 B=min(comb(21-q,3)+comb(q,2)*(21-q) for q in range(S%2,min(21,336-S)+1,2))
 if val<1330+8*max(0,B-19*L):continue
 base=2*O*(21-O)
 if abs(4*T-base)>4*L:continue
 counts[O]+=1;surv.append((O,U,W,T,L))
print('raw counts by odd agreement coords',sorted(raw.items()));print('moment survivors',sorted(counts.items()),'total',len(surv));print('O21',[(T,L)for O,U,W,T,L in surv if O==21]);

for o in sorted(counts): print("O",o, "T,L",sorted(set((T,L) for O,U,W,T,L in surv if O==o)))
