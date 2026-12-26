"""Exact all-order audit of the pumped fixed core and half triple.
Expanded base phases are affine run words. Actual swap-tail identity,
constant buffer recurrences, and safety of every intermediate phase
follow from finite symbolic equalities and linear run endpoints.
The twisted difference cycle's period is checked algebraically for
ALL integer pump values, excluding accidental new periods.
"""
from pathlib import Path
import sys,json
from fractions import Fraction
from collections import Counter
from affine_orbit_conflict import merged,signature,may_collide
from symbolic_buffer_safe import add,sub,nonneg
sys.path.insert(0,str(Path(__file__).parent/'core'))
from db_A_pair_gadget import encode,decode,orbit

def phase(S,i):
 n=len(S);a,j=divmod(i,n)
 return merged(tuple(((x+a)%5,l,P)for x,l,P in S[j:])+tuple(((x+a+1)%5,l,P)for x,l,P in S[:j]))
def tail(S):
 a,l,P=S[0];return merged(tuple((x,c,Q)for x,c,Q in ((a,l-1,P),)+S[1:]if c or any(Q)))
def G(S):
 return merged(tail(S)+(((S[0][0]+1)%5,1,(0,)),))
def hist(S,z):
 assert min(z)>=0 and sum(z)==5
 C=[(b,0)for b in z];N=(0,0)
 for a,l,P in S:C[a]=add(C[a],(l,P[0]));N=add(N,(l,P[0]))
 assert all(nonneg(sub(N,x))for x in C),(S,z,C,N)
 for i in range(5):
  R=add(C[i],C[(i+1)%5]);assert nonneg(sub(R,(2,0)))and nonneg(sub(add(N,(2,0)),R)),(S,z,R,N)

def raw(S):
 S=merged(S);D=[];Z=[]
 for i,(x,l,P)in enumerate(S):
  a=(S[i-1][0]-x-(i==0))%5
  if a:D.append(a);Z.append((l-1,P[0]))
  elif Z:Z[-1]=add(Z[-1],(l,P[0]))
  else:pref=(l,P[0])
 if (S[-1][0]-S[0][0]-1)%5==0:Z[-1]=add(Z[-1],pref)
 return D,Z

def period(S,oldlen):
 D,Z=raw(S);m=len(D);good=[]
 for r in range(1,m):
  if D[r:]+D[:r]!=D:continue
  equations=[sub(x,y)for x,y in zip(Z,Z[r:]+Z[:r])]
  if all(x==(0,0)for x in equations):good.append(r);continue
  # A nonidentical shift must not become a period at ANY t>=0.
  t=None;ok=True
  for a,b in equations:
   if b:
    q=Fraction(-a,b)
    if q<0 or q.denominator!=1 or (t is not None and t!=q):ok=False;break
    t=q
   elif a:ok=False;break
  assert not ok,(S,r,equations,t)
 r=min(good,default=m);p=(r+sum(x[0]for x in Z[:r]),sum(x[1]for x in Z[:r]))
 N=(sum(l for a,l,P in S),sum(P[0]for a,l,P in S));assert 5*p[0]==oldlen and p[1]*N[0]==p[0]*N[1],(S,p,N,oldlen)
 return p

def audit(base,weights,n,label):
 pp,z=base['next'],base['buffers'];m=5**(n-1);F=lambda s:s%m*5+(s//m+1)%5;FI=lambda s:(s%5-1)%5*m+s//5
 assert set(pp)==set(pp.values())==set(z);rem=set(pp);M={};templates=[]
 while rem:
  s=min(rem);o=[s];rem.remove(s);a=F(s)
  while a!=s:o.append(a);rem.remove(a);a=F(a)
  w=decode(s,n);S=tuple((a,1,(p,))for a,p in zip(w,weights(s)));templates.append(S);p=period(S,len(o));
  assert sum(x[2][0]for x in S) in (1,2)
  for i,u in enumerate(o):M[u]=phase(S,i)
  # Check symbolic return when base orbit wraps, including half-period.
  assert phase(S,len(o))==phase(S,0)
 for i,S in enumerate(templates):
  assert not any(may_collide(S,T)for T in templates[:i]),('pump orbit overlap',label,i)
 for s,t in pp.items():
  u=FI(t);A,U,T=M[s],M[u],M[t];assert tail(A)==tail(U),(label,s,t,A,U)
  assert A[0][0]==decode(s,n)[0]and (U[0][0]+1)%5==t%5
  q=list(z[s]);q[(A[0][0]+1)%5]+=1;q[(U[0][0]+1)%5]-=1;assert tuple(q)==z[t]
  hist(A,z[s]);hist(G(U),z[t]);hist(T,z[t])
 print(label,'all-order symbolic pumped orbit safety/recurrence',len(pp),'base phases',len(templates),'orbits',flush=True)
 return templates

def load(f):
 d=json.load(open(Path(__file__).parent/'core'/f));d=d.get('core',d);return {'next':{int(a):int(b)for a,b in d['next'].items()},'buffers':{int(a):tuple(b)for a,b in d['buffers'].items()}}
def run():
 for n,f in ((5,'dbreservoir-unsatcore-exact-5-5.json'),(7,'dbreservoir-color-compact-7-5.json')):audit(load(f),lambda s:[1]+[0]*(n-1),n,'base'+str(n))
 n=6;src=load('dbreservoir-color-fast-6-5.json');A=orbit(6,2);B=orbit(6,3);m=5**5;c=encode([0,0,3,0,3,3]);C=[c];F=lambda s:s%m*5+(s//m+1)%5;a=F(c)
 while a!=c:C.append(a);a=F(a)
 Q=set(A+B+C);base={'next':{s:src['next'][s]for s in Q},'buffers':{s:src['buffers'][s]for s in Q}};opts={min(A):(1,4),min(B):(0,3),min(C):(0,4)}
 audit(base,lambda s:[int(i in opts[s])for i in range(n)],n,'half triple')
if __name__=='__main__':run()
