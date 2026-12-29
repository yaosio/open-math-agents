"""Direct all-profile R=0 exact local marginal/Fourier relaxation.
Avoid repeating pair consistency search for each F2 candidate.  E3 fixed.
This checks only balanced triple marginals, not all codes.
"""
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
from collections import defaultdict
import sys,time,math,json
# Load exact residue/trace helpers without their drivers.
exec(open('exact_mod9_fourier_profiles.py').read().split('# Independent random actual')[0])
exec(open('mod27_trace_budget.py').read().split('from functools import lru_cache')[1].split('for f in sorted')[0].replace('\n@lru_cache','\n@lru_cache',1))
E3=int(sys.argv[1]);G=405*E3-311430;TE=[[I[e] for e in combinations(t,2)] for t in T]
atlas=defaultdict(list)
for l in (P/'balanced-triple-full-marginals.txt').read_text().splitlines():
 a,b,c,x,y,z,g=map(int,l.split());atlas[a,b,c].append((x,y,z,g))
@lru_cache(None)
def fp(x):
 n=dec(x);r=n.sum(1);c=n.sum(0)
 h=lambda v:int(((int(v[0])-int(v[1]))**2+(int(v[0])-int(v[2]))**2+(int(v[1])-int(v[2]))**2)//2)
 return (9*int((n*n).sum())-10004-2*(h(r)+h(c)))//6
@lru_cache(None)
def qq(x):n=dec(x);return int(sum(i*j*n[i,j] for i in range(3) for j in range(3))%3)
A=sorted({a for t in atlas for a in t});start=time.monotonic();totalnodes=leaves=passQ=pass9=pass27=profiles=0;found=[];capped=False
for p in combinations_with_replacement(A,7):
 if time.monotonic()-start>float(sys.argv[2] if len(sys.argv)>2 else 120):capped=True;break
 s=sum(p);hi=(735-15*s)//5;lo=max(0,(5880-120*s-G+24)//25)
 if hi<lo:continue
 f2allowed=[]
 for f2 in range(lo,hi+1):
  f3=735-15*s-5*f2;rem=G-15*f2-8*f3
  if rem<0 or rem%5:continue
  f6=rem//5
  if f6%3 or 0<f6<96:continue
  if f6==0 and len({a%3 for a in p})!=1:continue
  if p==(5,)*7 and f2==42 and f6<294:continue
  f2allowed.append(f2)
 if not f2allowed:continue
 opts=[atlas.get(tuple(p[i] for i in t),[]) for t in T]
 if any(not o for o in opts):continue
 dom=[None]*21
 for te,op in zip(TE,opts):
  for k,j in enumerate(te):
   a={x[k] for x in op};dom[j]=a if dom[j] is None else dom[j]&a
 if any(not d for d in dom):continue
 profiles+=1;pn=pl=pq=p9=p27=0;fset=set(f2allowed)
 symmetry=[[(I[k,i],I[k,i+1]) for k in range(i)] for i in range(1,6) if p[i]==p[i+1]]
 def prop(d,o):
  while True:
   Fs=[{fp(x) for x in a} for a in d];lo=sum(map(min,Fs));hi=sum(map(max,Fs));target=[i for i in f2allowed if lo<=i<=hi]
   if not target:return None,None
   L,H=target[0],target[-1];change=False
   for j,a in enumerate(d):
    b={x for x in a if lo-min(Fs[j])+fp(x)<=H and hi-max(Fs[j])+fp(x)>=L}
    if not b:return None,None
    if b!=a:d[j]=b;change=True
   for check in symmetry:
    for a,b in check:
     if len(d[a])!=1 or len(d[b])!=1:break
     i,j=next(iter(d[a])),next(iter(d[b]));
     if i>j:return None,None
     if i<j:break
   for k,te in enumerate(TE):
    good=[x for x in o[k] if all(x[h] in d[j] for h,j in enumerate(te))]
    if not good:return None,None
    if len(good)!=len(o[k]):o[k]=good;change=True
    for h,j in enumerate(te):
     a={x[h] for x in good}
     if a!=d[j]:d[j]=a;change=True
   if not change:return d,o
 def dfs(d,o):
  global pn,pl,pq,p9,p27,capped
  pn+=1
  if pn%1000==0 and time.monotonic()-start>float(sys.argv[2] if len(sys.argv)>2 else 120):capped=True;return
  if capped:return
  d,o=prop(d,o)
  if d is None:return
  if not all(len(a)==1 for a in d):
   j=min((j for j in range(21) if len(d[j])>1),key=lambda j:len(d[j]));
   for x in sorted(d[j]):
    a=d.copy();a[j]={x};dfs(a,o.copy())
    if capped:return
   return
  ids=tuple(next(iter(a)) for a in d);f2=sum(fp(x) for x in ids)
  if f2 not in fset:return
  pl+=1;f3=735-15*s-5*f2;goal=(G-15*f2-8*f3)//5
  q=np.asarray([qq(x) for x in ids],np.int16);diag=np.asarray([(-a)%3 for a in p],np.int16);v=(sup@diag+2*sp@q)%3;cost=int(np.sum(np.array([0,2,1])[v]));
  if cost>goal:return
  pq+=1;pm=[dec(x) for x in ids];single=[None]*7
  for (i,j),n in zip(E,pm):single[i]=n.sum(axis=1);single[j]=n.sum(axis=0)
  cs=[sorted({x[3] for x in z}) for z in o];M=math.prod(map(len,cs))
  if M>1000000:capped=True;print('CUBIC CAP',p,M,flush=True);return
  cub=np.asarray(list(product(*cs)),np.int16);xx,yy=residue(single,pm,cub)
  vals=np.sum((N[xx,yy]-1)//3,axis=1);ok=np.flatnonzero(vals<=goal);p9+=len(ok)
  for k in ok:
   x,y=xx[k],yy[k];lower=int(vals[k]);slack=goal-lower;extra=0
   for o in range(7):
    target=(100-3*sum(int(single[i][0]) for i in range(7) if i!=o)+9*sum(int(n[0,0]) for (i,j),n in zip(E,pm) if o not in (i,j)))%27
    dp={0:0}
    for i in range(32*o,32*(o+1)):
     nd={}
     for r,c in dp.items():
      for u,v in options(int(x[i]),int(y[i]),slack):
       if c+v<=slack:rr=(r+u)%27;nd[rr]=min(nd.get(rr,999),c+v)
     dp=nd
    extra+=dp.get(target,999)
    if extra>slack:break
   if extra<=slack:
    p27+=1
    if len(found)<1000:found.append((p,f2,goal,ids,cub[k].tolist(),lower,extra))
 dfs(dom,opts)
 totalnodes+=pn;leaves+=pl;passQ+=pq;pass9+=p9;pass27+=p27
 if pn>1 or pl:print('PROFILE',p,'nodes',pn,'arrays',pl,'Q',pq,'mod9',p9,'mod27',p27,flush=True)
 if capped:break
print('TOTAL E3',E3,'profiles',profiles,'nodes',totalnodes,'arrays',leaves,'Q',passQ,'mod9',pass9,'mod27',pass27,'capped',capped,'seconds',time.monotonic()-start,flush=True)
(P/f'full-R0-marginal-{E3}.json').write_text(json.dumps({'E3':E3,'profiles':profiles,'nodes':totalnodes,'arrays':leaves,'Q':passQ,'mod9':pass9,'mod27':pass27,'capped':capped,'examples':found}))
