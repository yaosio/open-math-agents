# Refine macro_search candidates using exact affine line and congruences.
# A unit eigen-direction may permit constant positive translation along it.
from fractions import Fraction as F
from math import gcd,lcm,ceil
import sys
from pathlib import Path
N=int(sys.argv[1]) if len(sys.argv)>1 else 10
exec(Path(__file__).with_name('macro_search.py').read_text().split('for k in range(1,N+1)')[0])
def egcd(a,b):
 if b==0:return abs(a),1 if a>0 else -1,0
 g,x,y=egcd(b,a%b);return g,y,x-(a//b)*y
def divcong(A,B,D):
 g=gcd(A,D)
 if B%g:return None
 d=D//g
 if d==1:return 0,1
 return ((-B//g)*pow(A//g,-1,d))%d,d
def merge(r,m,s,n):
 g=gcd(m,n)
 if (s-r)%g:return None
 k=n//g
 return ((r+m*((s-r)//g*pow(m//g,-1,k)%k))%lcm(m,n),lcm(m,n)) if k>1 else (r,m)
def ray_ok(word,p,q,x,y,delta):
 # State of prefix as (u,v)=k*(P,Q)+(X,Y).
 P,Q,X,Y=F(p),F(q),F(x),F(y);r,m=0,1;K=0
 def check(P,X,bound):
  nonlocal K
  if P<0:return False
  if P==0:return X>=bound
  K=max(K,ceil((bound-X)/P));return True
 def integ(P,X):
  nonlocal r,m
  D=lcm(P.denominator,X.denominator)
  hit=divcong(int(P*D),int(X*D),D)
  if hit is None:return False
  z=merge(r,m,*hit)
  if z is None:return False
  r,m=z;return True
 for z in word:
  if not check(P,X,1) or not check(Q,Y,1):return None
  if z=='A' and not check(Q-P,Y-X,1):return None
  if z=='B' and not check(P-Q,X-Y,2):return None
  if z=='a' and not check(P,X,3):return None
  if z=='b' and (not check(Q,Y,5) or not check(P,X,2)):return None
  a,b,c,d,e,f,den=M[z]
  P,Q,X,Y=(a*P+b*Q)/den,(c*P+d*Q)/den,(a*X+b*Y+e)/den,(c*X+d*Y+f)/den
  if not integ(P,X) or not integ(Q,Y):return None
 if delta.denominator!=1 or int(delta)%m:return None
 k=r+m*max(0,ceil(F(K-r,m)))
 return k,m,(x+p*k,y+q*k)
count={};special=[]
for w,l,den,p,q,H in candidates:
 if l!=den:continue
 a,b,c,d,e,f,den=H
 mu=F(a+d,den)-1
 wt=F(-q*e+p*f,den)
 if mu==1:
  if wt==0:special.append((w,p,q,H))
  count['unipotent'] =count.get('unipotent',0)+1
  continue
 line=wt/(1-mu)
 if line.denominator!=1:continue
 g,x,y=egcd(-q,p);assert g==1
 x*=int(line);y*=int(line)
 dx=F(a*x+b*y+e,den)-x;dy=F(c*x+d*y+f,den)-y
 delta=dx/p if p else dy/q
 assert dx==delta*p and dy==delta*q
 if delta<=0:continue
 count['integer_line_positive_translation']=count.get('integer_line_positive_translation',0)+1
 z=ray_ok(w,p,q,x,y,delta)
 if z:print('VALID RAY MACRO',w,'v',(p,q),'offset',(x,y),'delta',delta,'anchor',z)
print('counts',count,'unipotent invariant candidates',len(special))
for z in special[:20]:print('special',z)

ray_hits=[]
for w,p,q,H in special:
 a,b,c,d,e,f,den=H
 g,x0,y0=egcd(-q,p);assert g==1
 for line in range(-1000,1001):
  x,y=x0*line,y0*line
  dx=F(a*x+b*y+e,den)-x;dy=F(c*x+d*y+f,den)-y
  delta=dx/p if p else dy/q
  assert dx==delta*p and dy==delta*q
  if delta<=0:continue
  z=ray_ok(w,p,q,x,y,delta)
  if z:
   ray_hits.append((w,p,q,line,delta,z))
   if len(ray_hits)<50:print('UNIPOTENT GROWTH',w,'dir',(p,q),'line',line,'delta',delta,'anchor',z)
print('unipotent valid ray families',len(ray_hits))
