"""Symbolic orbit representatives of the previously constructed
five-letter core. A_w has exactly two nonzero twisted differences
both 2, so the whole family 1<=w<=floor(N/2) is covered. The
pumped base and even half-triple helper give a tiny affine
catalogue; membership can be proved for all parameter values.
This is not yet a general proof of core buffer transitions."""
from affine_orbit_conflict import signature,may_collide
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).parent/'core'))
from db_A_pair_gadget import encode,decode,orbit

def from_base(n):
 file='dbreservoir-unsatcore-exact-5-5.json'if n==5 else 'dbreservoir-color-compact-7-5.json'
 p=json.load(open(Path(__file__).parent/'core'/file));p=p.get('core',p)
 R={int(s)for s in p['next']};m=5**(n-1);F=lambda s:s%m*5+(s//m+1)%5;Q=[]
 while R:
  s=min(R);a=s;R.remove(s);w=decode(s,n)
  while (a:=F(a))!=s:R.remove(a)
  Q.append(tuple((x,1,(int(i==0),))for i,x in enumerate(w)))
 return Q
def half_helper():
 n=6;c=encode([0,0,3,0,3,3]);m=5**5;F=lambda s:s%m*5+(s//m+1)%5;C=[c];a=F(c)
 while a!=c:C.append(a);a=F(a)
 w=decode(min(C),6)
 return tuple((x,1,(int(i in (0,4)),))for i,x in enumerate(w))
BASE={n:from_base(n)for n in(5,7)};HALF=half_helper()
def length(S):return sum(l for a,l,P in S),tuple(sum(P[i]for a,l,P in S)for i in range(len(S[0][2])))
def match_all(S,T,scale=1):
 # T's single pump parameter is N-baseN for scale1, N/2-3
 # for scale2. Compare zero lengths after multiplying by scale.
 a,A=signature(S);b,B=signature(T)
 if a!=b:return False
 N,NN=length(S);n,_=length(T)
 for U in A:
  for V in B:
   if all(tuple(scale*x for x in X)==(scale*y[0]+y[1]*(N-scale*n//scale),)+tuple(y[1]*p for p in NN) for X,y in zip(U,V)):return True
 return False
def match_template(S,T,scale=1):
 a,A=signature(S);b,B=signature(T)
 if a!=b:return False
 N,NN=length(S);n,_=length(T)
 # scale * t = N - n, with n=5,7 or 6.
 for U in A:
  for V in B:
   if all(tuple(scale*x for x in X)==(scale*y[0]+y[1]*(N-n),)+tuple(y[1]*p for p in NN)for X,y in zip(U,V)):return True
 return False
def all_core(S):
 K,_=signature(S)
 if K==(2,2):return True
 N,NN=length(S)
 # possible N modulo4 from affine parameters (nonnegative).
 from math import gcd
 g=4
 for c in NN:g=gcd(g,c)
 R=[r for r in range(4)if (r-N)%g==0]
 for r in R:
  base=5 if r in(0,1)else 7
  if any(match_template(S,T)for T in BASE[base]):continue
  if r%2==0 and match_template(S,HALF,2):continue
  return False
 return True
def might_core(S):
 K,_=signature(S)
 if K==(2,2):return True
 return any(may_collide(S,T)for Q in BASE.values()for T in Q)or may_collide(S,HALF)
def test():
 from attach_exceptions import key
 for n in(12,20,30):
  C=json.load(open(Path(__file__).parent/'core'/f'dbsymbolic-core-{n}-5.json'))
  old={key(tuple(decode(s,n)))for s in C['orbit_reps']}
  new={key(tuple([0]*(n-w)+[3]*w))for w in range(1,n//2+1)}
  Q=BASE[5 if n%4 in(0,1)else 7]
  for S in Q:new.add(key(tuple(a for a,l,P in S for _ in range(l+P[0]*(n-sum(x[1]for x in S))))))
  if not n%2:new.add(key(tuple(a for a,l,P in HALF for _ in range(l+P[0]*(n//2-3)))))
  assert old==new,(n,len(old),len(new),old-new,new-old)
  print(n,len(new),'exact core orbit catalogue',flush=True)
 # nohead residual core count
 import collections
 S=json.load(open('nohead-canonical-symbolic-unresolved.json'));C=collections.Counter()
 for s,z in S:
  T=tuple((a,l,tuple(P))for a,l,P in s)
  C['core'if all_core(T)else'other']+=1
 print('unresolved symbolic families',C)
if __name__=='__main__':test()
