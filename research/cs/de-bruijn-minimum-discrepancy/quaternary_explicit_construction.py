"""Deterministic construction from the explicit marker/spine/boundary proof.
No stochastic search or fallback fixed color law. Enumerating the output
words is unavoidable; the lemma reduces reachability to orbit joins.
"""
from quaternary_boundary import *
from itertools import product
import json,time,sys,collections
def build(N):
 t=time.perf_counter();m=4**(N-1);M=4*m;F=lambda s:s%m*4+(s//m+1)%4
 O=[];oid=[-1]*M;C=[];A=[];kind=[];sp=spine(N)
 B={min((a:=pad(N,p))[i:]+a[:i] for i in range(N)):c for path in paths for p,c in path}
 d,p,_=seven_core(N)
 def digits(s):return tuple((s//4**(N-1-i))%4 for i in range(N))
 for s in range(M):
  if oid[s]>=0:continue
  q=[];u=s
  while oid[u]<0:oid[u]=len(O);q.append(u);u=F(u)
  O.append(q)
  if s in d:A.append(set());C.append(None);kind.append('core');continue
  words=[digits(u)for u in q];allowed=set(range(4))
  for a in words:
   sa=set(a)
   if len(sa)==1:allowed-=sa
   if sa<={0,1}:allowed-={0,1}
   if sa<={1,2}:allowed-={1,2}
  A.append(allowed);a=words[0];key=canon(a)
  marks=sorted(w for w in words if w[-1]==0 and w.count(2)==1 and w.count(3)==0 and w.index(2)>0)
  marked=2-marks[0][marks[0].index(2)-1] if marks else None
  choices=[]
  if len(allowed)==1:choices.append((next(iter(allowed)),'forced'))
  if marked is not None:choices.append((marked,'marker'))
  if key in sp:choices.append((sp[key],'spine'))
  if key in B:choices.append((B[key],'boundary'))
  if choices:
   c=choices[0][0];assert all(cc==c for cc,k in choices)and c in allowed,(N,s,choices,allowed)
   C.append(c);kind.append(choices[0][1])
  else:C.append(None);kind.append('free')
 co={oid[s]for s in d};seen=set(co);Q=collections.deque(d);joins=[]
 def attach(u,v,cd):
  j=oid[v];assert j not in seen and cd in A[j] and p[u]==F(u)
  seen.add(j)
  for x in O[j]:p[x]=F(x);d[x]=cd;Q.append(x)
  p[u],p[v]=p[v],p[u];joins.append((u,v,cd))
 # First join precisely the fixed special families. 
 while Q:
  u=Q.popleft()
  if p[u]!=F(u):continue
  v=(d[u]-1)%4*m+u%m;j=oid[v];cd=(u//m+1)%4
  if j not in seen and C[j]==cd:attach(u,v,cd)
 forced=sum(k=='forced'for k in kind)
 assert all(j in seen for j,k in enumerate(kind)if k=='forced'),(N,'missing forced')
 mid=len(seen);step1=len(joins)
 # All others free: greedily use any available frontier edge, changing
 # their formerly unneeded tentative color to the required one.
 Q=collections.deque(p)
 while Q:
  u=Q.popleft()
  if p[u]!=F(u):continue
  v=(d[u]-1)%4*m+u%m;j=oid[v];cd=(u//m+1)%4
  if j not in seen:attach(u,v,cd)
 assert len(seen)==len(O)
 s=0;word=[];seenword=set()
 while s not in seenword:
  seenword.add(s);word.append(s//m);s=p[s]
 assert s==0 and len(word)==M
 # independent cyclic window and extrema replay
 windows=set();x=0
 for c in word[-N:]:x=x*4+c
 for c in word:x=(x%m)*4+c;windows.add(x)
 assert len(windows)==M
 for a in range(4):
  for b in range(a):
   z=lo=hi=0
   for x in word:z+=int(x==a)-int(x==b);lo=min(lo,z);hi=max(hi,z)
   assert z==0 and hi-lo<=N
 print(N,'orbits',len(O),'forced',forced,'fixed reached',mid,'fixed joins',step1,'all joins',len(joins),'windows',M,'time',round(time.perf_counter()-t,3),flush=True)
 if N>=9:
  out={'n':N,'word':word,'joins':joins,'fixedReached':mid,'forced':forced}
  json.dump(out,open(f'quaternary-explicit-{N}.json','w'),separators=(',',':'))
if __name__=='__main__':
 for N in map(int,sys.argv[1:]or ['9','10']):build(N)
