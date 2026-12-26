from quaternary_spine import *
from itertools import product
def get(n,w,used,extra=()):
 a=(1,)*w+(0,)*(n-w);target=(3,)+(1,)*(w+1)+(0,)*(n-w-2)
 J=tuple(sorted(set((0,w,w+1)+extra)))
 orig=tuple(a[j]for j in J);goal=tuple(target[j]for j in J)
 def word(t):
  b=list(a)
  for j,v in zip(J,t):b[j]=v
  return tuple(b)
 p={orig:None};Q=[orig]
 for t in Q:
  if t==goal:
   R=[]
   while t is not None:
    x=word(t);d=(3+sum(orig)-sum(t))%4
    R.append((x,d,t));t=p[t]
   return R[::-1]
  for j in range(len(J)):
   for k in range(4):
    t2=t[:j]+(k,)+t[j+1:]
    if t2 in p:continue
    x=word(t2);c=(3+sum(orig)-sum(t2))%4;key=canon(x)
    if t2!=goal:
     if not free(x) or key in core(n):continue
     mc=marker_color(x)
     if mc is not None and mc!=c:continue
     if key in used and used[key]!=c:continue
    Q.append(t2);p[t2]=t
for n in range(7,21):
 used={};cnt=Counter();bad=[]
 for w in range(3,n-3):
  for extra in [(),(1,), (n-2,),(1,n-2)]:
   P=get(n,w,used,extra)
   if P:break
  if P:
   conflict=False
   for a,c,t in P[1:-1]:
    k=canon(a)
    if k in used and used[k]!=c:conflict=True
    used[k]=c
   if conflict:bad.append((w,'internal collision'))
   cnt[len(P)-1,extra]+=1
   if n==12:print(w,extra,[(t,c) for a,c,t in P])
  else:bad.append(w)
 print(n,cnt,'bad',bad,flush=True)
