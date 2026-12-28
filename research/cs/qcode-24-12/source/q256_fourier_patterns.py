#!/usr/bin/env python3
"""Exact necessary Fourier pattern statistics for Q256 rare words."""
from itertools import product
from collections import Counter
def labels(T,ks):
 return [0]*(T-12)+sum(([2*j]*(4-k)+[2*j+1]*k for j,k in zip((1,2,3),ks)),[])
def pats(T,ks):
 lab=labels(T,ks)
 masks=[sum(1<<i for i,q in enumerate(lab) if (l&q).bit_count()%2) for l in range(8)]
 cnt=Counter();allow=[]
 for u in range(1<<T):
  ds=T-12;ps=[((u>>(ds+4*i))&15).bit_count()%2 for i in range(3)]
  if len(set(ps))>1:continue
  poss=None
  for l in range(8):
   S=T-2*(u^masks[l]).bit_count()
   pp={(16*n-20-2*S)*(-1 if l&1 else 1) for n in range(3)}
   poss=pp if poss is None else poss&pp
   if not poss:break
  if poss:cnt[len(poss)]+=1;allow.append((u,tuple(sorted(poss))))
 return allow,cnt
if __name__=='__main__':
 for T in (14,15):
  for ks in ((2,2,2),(1,1,1),(0,2,2),(0,0,0)):
   a,c=pats(T,ks);print(T,ks,len(a),c,'zero',next((v for u,v in a if u==0),None))

def write_cases():
 from pathlib import Path
 from itertools import product
 root=Path('/tmp/q256patterns');root.mkdir(exist_ok=True)
 for T in (14,15):
  ds=T-12;C=108-2*T
  for ks in product((0,2),repeat=2) if T==14 else [(1,1)]:
   for kc in ((0,2,4) if T==14 else (1,3)):
    ks3=ks+(kc,)
    lab=labels(T,ks3)
    # Normalize one element of categories A and B to zero D offset.
    # The selected representative is parity0 (first in each group).
    valid=[u for u in range(1<<T) if not (u>>ds&1) and not (u>>(ds+4)&1) and len({((u>>(ds+4*i))&15).bit_count()%2 for i in range(3)})==1]
    basis=[];piv={}
    for u in valid:
     v=u
     while v and v.bit_length()-1 in piv:v^=piv[v.bit_length()-1]
     if v:piv[v.bit_length()-1]=v;basis.append(u)
    vals=[0]
    for b in basis:vals += [x^b for x in vals]
    assert len(vals)==len(valid) and set(vals)==set(valid)
    allowed=dict(pats(T,ks3)[0])
    assert 0 not in allowed # D evaluation map injective.
    out=root/f'{T}-{ks3[0]}{ks3[1]}{ks3[2]}.txt'
    with out.open('w') as f:
     print(T,len(basis),*lab,file=f)
     for u in vals:
      p=[x*x for x in allowed.get(u,[]) if abs(x)<=C]
      print(u,min(p) if p else -1,max(p) if p else -1,file=f)
    print(out.name,'ambient',len(basis),'allowed',sum(u in allowed for u in vals),flush=True)
if __name__=='__main__':write_cases()
