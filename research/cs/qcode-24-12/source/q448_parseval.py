#!/usr/bin/env python3
"""Exact aggregate Parseval test on small quotient occupancy profiles."""
from q448_pattern_images import *
from functools import lru_cache
from collections import Counter
@lru_cache(None)
def norms(T,zero=False,pat=0):
 r=[[0]*8 for _ in range(8)]
 for u in range(1,8):
  for v in range(1,8):
   a=20*(s[u]-1)*(s[v]-1)+2*sum((-1 if pat>>i&1 else 1)*(sg(u,x^1)-1)*(sg(v,y^1)-1) for i,(x,y) in enumerate(T))
   if a%16:return set()
   r[u][v]=a//16-3*zero
 goal=8*sum((-1 if pat>>i&1 else 1) for i,z in enumerate(T) if z==(1,1))-3*zero;rr=sum(map(sum,r));possible=set()
 for z in ([1] if zero else range(3)):
  num=goal-rr+64*z
  if num%8:continue
  need=num//8
  for row in product(range(3),repeat=7):
   a=[z,*row];want=need-sum(s[u]*a[u] for u in range(8));val={z:1<<sum(t*t for t in a)}
   for v in range(1,8):
    choices=[]
    for b in range(3):
     vv=[b]+[s[u]*s[v]*(r[u][v]+s[u]*a[u]+s[v]*b-z) for u in range(1,8)]
     if min(vv)>=0 and max(vv)<=2:choices.append((s[v]*b,sum(x*x for x in vv)))
    if not choices:break
    nxt={}
    for k,ms in val.items():
     for d,w in choices:nxt[k+d]=nxt.get(k+d,0)|(ms<<w)
    val=nxt
   else:
    bits=val.get(want,0)
    while bits:
     k=(bits&-bits).bit_length()-1;possible.add(k);bits&=bits-1
 tdict=Counter()
 for i,z in enumerate(T):tdict[z]+=(-1 if pat>>i&1 else 1)
 tdict[0,0]+=10 # B=20+2 T
 const=4*sum(x*x for x in tdict.values())
 # h0 corrected n0'=4 not1, and C coefficients shifted by |D|/4=8
 shift=4*15+16*(44-2*len(T))+14*64 if zero else 0
 return {4*k-const+shift for k in possible if 4*k-const+shift>=0}
if __name__=='__main__':
 cnt=Counter();surv=[]
 for t in (2,3):
  for TT in combinations_with_replacement(points,t):
   if not feasible(TT,True) or not feasible(TT):continue
   for V in possible_images(TT):
    cnt[t,'image']+=1
    A=norms(TT,True);B={p:norms(TT,False,p) for p in V}
    if not A or any(not b for b in B.values()):continue
    target=32*(156-2*t);mask=sum(1<<x for x in A if x<=target);lim=(1<<(target+1))-1
    n=32//len(V)
    for p in V:
     for _ in range(n-(p==0)):
      nxt=0
      for z in B[p]:nxt|=mask<<z
      mask=nxt&lim
    if mask>>target&1:
     cnt[t,'parseval']+=1
     surv.append((TT,sorted(V)))
 print(cnt,'first',surv[:8],flush=True)
 import json;open('/tmp/q448-parseval-surv.json','w').write(json.dumps(surv))
