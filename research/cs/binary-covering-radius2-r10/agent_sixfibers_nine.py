#!/usr/bin/env python3
"""Exact 9+9 nonlinear fibers. Normalize double line in both axes to 0."""
from agent_sixfibers import mul,L,Q
from itertools import combinations
import time,json
selected=[None,0,1,2];omitted=[3,4,5,6,7]
# for all four selected projections one repeated line, others once; orient x/y doubles at zero.
req=sum(1<<d for s in omitted for d in L(s)[1:])
def enum():
 C=[]
 def rec(x,T,ym,dupy,sm,dups,tm,dupt):
  if x==8:
   assert len(T)==9
   mask=sum(1<<a for a in T);dmask=0
   for a,b in combinations(T,2):dmask |= 1<<(a^b)
   C.append((mask,dmask,tuple(T))); return
  for yys in (combinations(range(8),2) if x==0 else ((y,) for y in range(8))):
   yp,yd,sp,sd,tp,td=ym,dupy,sm,dups,tm,dupt; ok=True
   for y in yys:
    if yp>>y&1:
     if y!=0 or yd:ok=False;break
     yd=True
    yp|=1<<y
    z=y^x
    if sp>>z&1:
     if sd:ok=False;break
     sd=True
    sp|=1<<z
    z=y^mul(x,2)
    if tp>>z&1:
     if td:ok=False;break
     td=True
    tp|=1<<z
   if ok:rec(x+1,T+[x+8*y for y in yys],yp,yd,sp,sd,tp,td)
 rec(0,[],0,False,0,False,0,False)
 return C
def verify(A,B):
 S=[(q<<6)|t for q,s in zip(Q[:4],selected) for t in L(s)]+[(Q[4]<<6)|t for t in A]+[(Q[5]<<6)|t for t in B]
 assert len(S)==50 and len({a^b for a,b in combinations(S,2)})==1023
 print('SOLUTION',A,B,flush=True);json.dump({'columns':[s for s in S if s]},open('radius2/agent-sixfibers-two-solution.json','w'))
if __name__=='__main__':
 t=time.time(); C=enum();print('normalized 9-sets',len(C),'secs',time.time()-t,flush=True)
 # discard candidates with identical difference masks and pair correlations? exact iterate.
 tested=0;gooddif=0;best=0
 for i,(am,ad,A) in enumerate(C):
  for bm,bd,B in C[i:]:
   tested+=1
   if (ad|bd)&req!=req:continue
   gooddif+=1
   cnt=len({a^b for a in A for b in B})
   if cnt>best:best=cnt;print('best cross',best,'at',A,B,flush=True)
   if cnt==64:
    verify(A,B);raise SystemExit
 print('done',tested,gooddif,best,'secs',time.time()-t,flush=True)
