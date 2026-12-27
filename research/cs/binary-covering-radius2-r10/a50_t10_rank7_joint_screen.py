from itertools import product,combinations
from functools import lru_cache
# H0 rank7, quotient 2D. Residual mass profiles complete by direct root Fourier inverse.
def inv4(f):
 return tuple(sum(a*(-1)**((i*j if False else i&j).bit_count()%2) for i,a in enumerate(f)) for j in range(4))
roots=[]
for g in [0,1]:
 for W in product(*[range(-16,17,4) if (u&g).bit_count()%2 else range(-14,15,4) for u in (1,2,3)]):
  f=inv4((50,*W));R=inv4((103,*((w*w-246)//2 for w in W)))
  if f[0]<80 or any(x<0 or x%4 for x in f+R):continue
  roots.append((g,tuple(x//4 for x in f),tuple(x//4 for x in R)))
print('roots',roots,flush=True)
@lru_cache(None)
def vals(k,g,root):
 G,F,M=roots[root];X=10-2*k
 S=[]
 for u in range(4):
  h=g^((u&G).bit_count()%2);S.append([w for w in (range(-16,17,4) if h else range(-14,15,4)) if abs((w*w-2*X*X-46)//2)<=103])
 A=set()
 for W in product(*S):
  f=inv4(W)
  if any(v%4 or abs(v-8*X*(i==0))>4*(m-20*(i==0)) or (v-4*m)%8 for i,(v,m) in enumerate(zip(f,F))):continue
  x=tuple((w*w-2*X*X-46)//2 for w in W);q=inv4(x)
  if any(v%4 or abs(v)>4*m or (v-4*m)%8 for v,m in zip(q,M)):continue
  A.add(tuple(v//4 for v in q)+tuple(v//4-2*X*(i==0) for i,v in enumerate(f)))
 return tuple(sorted(A))

@lru_cache(None)
def hist(sig,root):
 G,F,M=roots[root];M=M+(F[0]-20,*F[1:]);n=len(sig)
 if n==1:return (tuple(M),)
 H=hist(sig[:n//2],root);out=[]
 for h in H:
  # enumerate joint high-half transform and prune by pairwise inverse.
  layers=[[(v,) for v in vals(*s,root)] for s in sig[n//2:]]
  step=1
  while step<n//2:
   B=[tuple(sum(h[i*8+j] for i in range(k,n//2,2*step))for j in range(8))for k in range(2*step)]
   new=[]
   for i in range(0,len(layers),2):
    L=[]
    for a,b in product(layers[i],layers[i+1]):
     x=tuple(tuple(u+v for u,v in zip(p,q))for p,q in zip(a,b))
     y=tuple(tuple(u-v for u,v in zip(p,q))for p,q in zip(a,b))
     z=x+y
     if all(abs(v)<=2*m and (v-2*m)%4==0 for p,q in zip(z,B) for v,m in zip(p,q)):
      L.append(tuple(tuple(v//2 for v in p)for p in z))
    new.append(L)
   layers=new;step*=2
   if any(not a for a in layers):break
  if step==n//2:
   for a in layers[0]:
    v=tuple(v for row in a for v in row)
    if all(abs(x)<=m and (x-m)%2==0 for x,m in zip(v,h)):
     out.append(tuple((m+x)//2 for x,m in zip(v,h))+tuple((m-x)//2 for x,m in zip(v,h)))
  if len(out)>100000:raise OverflowError
 return tuple(out)
def sig(b,g):
 v=[0]
 for x in b:v += [x^y for y in v]
 return tuple((x.bit_count(),(x&g).bit_count()%2) for x in v)
def rank(b):
 p={}
 for x in b:
  while x:
   i=x.bit_length()
   if i not in p:p[i]=x;break
   x^=p[i]
 return len(p)
groups=[(3,1,3,3),(1,1,3,5),(4,2,2,2),(2,2,2,4),(0,2,2,6),(0,2,4,4),(1,3,3,3)]
for t,G in enumerate(groups):
 z,a,b,c=G;P=[];start=0
 for n in G:P.append(list(range(start,start+n)));start+=n
 ed=[1<<i for i in P[0]]+[(1<<i)|(1<<j) for p in P[1:] for i,j in combinations(p,2)]
 # gamma zero on constant characters: normalized arbitrary index parity functional.
 # gamma nonzero: all chosen independent basis character lifts can be gamma0.
 for root,(rg,F,M) in enumerate(roots):
  if root==3:continue # swap of two nonzero quotient coords, equivalent to root1
  cases=[]
  for v in product(range(z+1),*(range(n//2+1) for n in G[1:])) if not rg else [(0,0,0,0)]:
   if sum(v)%2 and all(n%2==0 for n in G[1:]):continue
   g=sum(1<<i for p,k in zip(P,v) for i in p[:k])
   bad=False;caps=0;seen=set()
   for d in [1,2]:
    for b in combinations(ed,d):
     if rank((*b,1023))!=d+1:continue
     s=sig(b,g)
     if s in seen:continue
     seen.add(s)
     try:
      if not hist(s,root):bad=True;print('BAD',t,root,v,d,b,flush=True);break
     except OverflowError:caps+=1
    if bad:break
   if not bad:print('LIVE',t,root,v,caps,flush=True)
   hist.cache_clear()
