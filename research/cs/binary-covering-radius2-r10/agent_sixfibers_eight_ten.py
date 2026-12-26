#!/usr/bin/env python3
"""Exact 8+10 nonlinear fibers; normalize size10 repeated x-lines and one repeated y."""
from agent_sixfibers import mul,L,Q
from itertools import combinations
import time,json
selected=[None,0,1,2];omitted=[3,4,5,6,7]
req=sum(1<<d for s in omitted for d in L(s)[1:])
def dif(T):
 dmask=0
 for a,b in combinations(T,2):dmask |= 1<<(a^b)
 return dmask
def enum(n,profile):
 C=[]
 # profile x row occupancies; allow n-8 duplicates in each other selected dir.
 limit=n-8
 def rec(x,T,ym,dy,sm,ds,tm,dt,yzero):
  if x==8:
   assert len(T)==n
   if n==10 and not yzero:return
   C.append((dif(T),tuple(T))); return
  for yys in combinations(range(8),profile[x]):
   if n==8 and x==0 and yys!=(0,):continue
   yp,yd,sp,sd,tp,td,yz=ym,dy,sm,ds,tm,dt,yzero; ok=True
   for y in yys:
    if yp>>y&1:
     yd+=1
     if y==0:yz=True
     if yd>limit:ok=False;break
    yp|=1<<y
    z=y^x
    if sp>>z&1:
     sd+=1
     if sd>limit:ok=False;break
    sp|=1<<z
    z=y^mul(x,2)
    if tp>>z&1:
     td+=1
     if td>limit:ok=False;break
    tp|=1<<z
   if ok:rec(x+1,T+[x+8*y for y in yys],yp,yd,sp,sd,tp,td,yz)
 rec(0,[],0,0,0,0,0,0,False)
 return C
def verify(A,B):
 S=[(q<<6)|t for q,s in zip(Q[:4],selected) for t in L(s)]+[(Q[4]<<6)|t for t in A]+[(Q[5]<<6)|t for t in B]
 assert len(S)==50 and len({a^b for a,b in combinations(S,2)})==1023
 print('SOLUTION',A,B,flush=True);json.dump({'columns':[s for s in S if s]},open('radius2/agent-sixfibers-two-solution.json','w'))
if __name__=='__main__':
 t=time.time(); A=enum(8,[1]*8); print('8-sets',len(A),'distinct dif cardinalities',sorted(set(d.bit_count() for d,_ in A)),flush=True)
 test=gooddif=best=0
 for prof in [[3]+[1]*7,[2,2]+[1]*6]:
  B=enum(10,prof); print('10-sets',prof,len(B),'secs',time.time()-t,flush=True)
  for ad,a in A:
   for bd,b in B:
    test+=1
    if (ad|bd)&req!=req:continue
    gooddif+=1;cnt=len({x^y for x in a for y in b})
    if cnt>best:best=cnt;print('best cross',best,'at',a,b,flush=True)
    if cnt==64:
     verify(a,b);raise SystemExit
 print('done',test,gooddif,best,'secs',time.time()-t,flush=True)
