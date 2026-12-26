#!/usr/bin/env python3
"""Three fixed F8 directions and three nonlinear fibers, sizes (8,9,9) or (8,8,10)."""
from agent_sixfibers import mul,L,Q
from itertools import combinations
import time,json,sys
selected=[None,0,1];omitted=[2,3,4,5,6,7]
req=sum(1<<d for s in omitted for d in L(s)[1:])
def dif(T):
 dmask=0
 for a,b in combinations(T,2):dmask |= 1<<(a^b)
 return dmask
def enum(n,profile):
 C=[];limit=n-8
 def rec(x,T,ym,dy,sm,ds,yzero):
  if x==8:
   assert len(T)==n
   if n>=9 and not yzero:return
   C.append((dif(T),tuple(T)));return
  for yys in combinations(range(8),profile[x]):
   if n==8 and x==0 and yys!=(0,):continue
   yp,yd,sp,sd,yz=ym,dy,sm,ds,yzero;ok=True
   for y in yys:
    if yp>>y&1:
     yd+=1
     if y==0:yz=True
     if yd>limit:ok=False;break
    yp|=1<<y;z=y^x
    if sp>>z&1:
     sd+=1
     if sd>limit:ok=False;break
    sp|=1<<z
   if ok:rec(x+1,T+[x+8*y for y in yys],yp,yd,sp,sd,yz)
 rec(0,[],0,0,0,0,False);return C
def cross(a,b):return len({x^y for x in a for y in b})==64
def verify(A,B,C):
 S=[(q<<6)|t for q,s in zip(Q[:3],selected) for t in L(s)]+[(Q[3]<<6)|t for t in A]+[(Q[4]<<6)|t for t in B]+[(Q[5]<<6)|t for t in C]
 assert len(S)==50 and len({a^b for a,b in combinations(S,2)})==1023
 print('SOLUTION',A,B,C,flush=True);json.dump({'columns':[s for s in S if s]},open('radius2/agent-sixfibers-three-solution.json','w'))
if __name__=='__main__':
 t=time.time(); C8=enum(8,[1]*8);print('8-sets',len(C8),'nonlinear',sum(d.bit_count()>7 for d,_ in C8),flush=True)
 # Exclude linear targets already covered by 4 linear theorem
 C8=[(d,a) for d,a in C8 if d.bit_count()>7]
 if len(sys.argv)>1 and sys.argv[1]=='ten':
  for prof in [[3]+[1]*7,[2,2]+[1]*6]:
   C10=enum(10,prof);print('10-sets',prof,len(C10),'secs',time.time()-t,flush=True)
   tests=good=0
   for (ad,a),(bd,b) in combinations(C8,2):
    if ad&bd:continue # two 8-fibers tile uniquely iff no shared nonzero difference
    for cd,c in C10:
     tests+=1
     if (ad|bd|cd)&req!=req:continue
     good+=1
     if cross(a,c) and cross(b,c):verify(a,b,c);raise SystemExit
   print('done',tests,good,'secs',time.time()-t,flush=True)
 else:
  C9=enum(9,[2]+[1]*7);print('9-sets',len(C9),'secs',time.time()-t,flush=True)
  tests=good=0
  for ad,a in C8:
   C=[(d,b) for d,b in C9 if cross(a,b)]
   for (bd,b),(cd,c) in combinations(C,2):
    tests+=1
    if (ad|bd|cd)&req!=req:continue
    good+=1
    if cross(b,c):verify(a,b,c);raise SystemExit
  print('done',tests,good,'secs',time.time()-t,flush=True)
