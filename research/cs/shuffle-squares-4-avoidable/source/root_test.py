from pathlib import Path
exec(open(Path(__file__).resolve().parent/'greedy_test.py').read().split("F=['']")[0])
def roots(w):
 R=set()
 def f(i,q,u):
  if i==len(w):
   if not q:R.add(u)
   return
  if len(q)>len(w)-i:return
  c=w[i]
  if q and q[0]==c:f(i+1,q[1:],u)
  f(i+1,q+c,u+c)
 f(0,'','')
 return R
def free(w):return not any(ss(w[i:j]) for i in range(len(w)) for j in range(i+2,len(w)+1,2))
F=['']
for n in range(1,17):
 N=[];bad=0;fails=0;failfirst=None;multi=0;anynonfree=0
 for w in F:
  for c in '0123'[:min(4,1+len(set(w)))]:
   v=w+c; b=[i for i in range(n%2,n,2) if ss(v[i:])]
   if not b:N.append(v)
   elif b==[0]:
    bad+=1; R=roots(v)
    if len(R)>1:multi+=1
    if not all(map(free,R)):anynonfree+=1
    if not any(map(free,R)):
     fails+=1
     if failfirst is None:failfirst=(v,R)
 print(n,len(N),bad,multi,anynonfree,fails,failfirst,flush=True)
 F=N
