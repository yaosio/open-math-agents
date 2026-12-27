"""Independent direct histogram domain propagation; no third/fourth moment coefficient formulas."""
from collections import defaultdict,Counter
from itertools import combinations
from pathlib import Path
import re,time
K=16;M=64

def sign(u,h):return (-1)**((u&h).bit_count())
def q(u,typ):return bool((u&1) and (u&2))^bool((u&4) and (u&8))^bool(typ and ((u&3).bit_count()&1))
def histograms(words,n,start=()):
 if len(words)==1:
  yield start+(n,)
 else:
  for x in range(n+1):yield from histograms(words[1:],n-x,start+(x,))
tab=[defaultdict(set)for _ in range(3)]
for typ,W,n,root in [(0,[1,-7,9],63,49),(1,[1,-7,9],64,0),(2,[-11,-3,5,13],64,0)]:
 for count in histograms(W,n):
  s=[sum(c*w**i for c,w in zip(count,W))+root**i for i in range(1,5)]
  if s[0]%64 or s[1]%64:continue
  tab[typ][s[0]//64,s[1]//64].add((s[2],s[3]))
Jlist=[]
for n in (1,2,3,4):
 for b in combinations(range(1,16),n):
  J={0}
  for x in b:J|={y^x for y in J}
  if len(J)==2**n and J not in Jlist:Jlist.append(J)
def test(mask,d,typ):
 O=[h for h in range(K)if mask>>h&1]
 V=[]
 for u in range(K):
  f=sum(sign(u,h)for h in O);n=49+2*sum(sign(u,h)*d[h]for h in range(1,K))
  dom=tab[(0 if u==0 else 2 if q(u,typ) else 1)][f,n]
  if not dom:return False
  V.append(set(dom))
 # Build exact inequalities (LHS≤RHS) on chosen H3 or H4 per coset.
 rows=[]
 for J in Jlist:
  b=len(J);M0=1024//b;D=sum(d[h]for h in J)
  classes=defaultdict(list)
  for u in range(K):classes[tuple(sign(u,h)for h in sorted(J))].append(u)
  U0=classes.pop((1,)*b)
  base=-M0*(49+2*D)**2-8*b*M0*(1176-D)+4*b*b*M0*(M0-1)
  allnorm=0
  for signs,U in classes.items():
   n=49+2*sum(d[h]*s for h,s in zip(sorted(J),signs))
   allnorm+=n*n
   rows.append((1,[(u,1)for u in U]+[(u,-1)for u in U0],base+M0*n*n))
  rows.append((1,[(u,1)for C in classes.values()for u in C]+[(u,1-b)for u in U0],(b-1)*base+M0*allnorm))
 # total A-pair excess energy bounds
 rows.append((1,[(u,1)for u in range(K)],1024*(49**2+4*(1023+2*153+9*153))))
 rows.append((1,[(u,-1)for u in range(K)],-1024*(49**2+4*(1023+2*153+153))))
 mo=Counter(a^b for a,b in combinations(O,2));trip=Counter(a^b^c for a,b,c in combinations(O,3))
 for h in range(K):
  z=145*(h in O)+6*(trip[h]+sum(d[h^x]-mo[h^x]for x in O if x!=h))
  bound=max(z,98+47*(h in O))
  rows.append((0,[(u,-sign(u,h))for u in range(K)],-1024*bound))
 # Each inequality can reject an individual H3/H4 pair if even all the
 # other domains' most favorable choices do not reach it.
 while True:
  changed=False
  for i,terms,rhs in rows:
   mins=[min(c*x[i] for x in V[u])for u,c in terms];s=sum(mins)
   if s>rhs:return False
   for (u,c),v in zip(terms,mins):
    T={x for x in V[u]if s-v+c*x[i]<=rhs}
    if not T:return False
    if T!=V[u]:changed=True;V[u]=T
  if not changed:return True
for typ,name in [(0,'hyperbolic'),(1,'elliptic')]:
 t=time.monotonic();count=0
 for line in Path(f'rank4-{name}-profiles.txt').read_text().splitlines():
  mat=re.match(r'survivor mask=(\d+) d=([0-9,]+)',line);assert mat
  d=[0]+list(map(int,mat[2].strip(',').split(',')))
  assert not test(int(mat[1]),d,typ),line
  count+=1
 print(name,'independent direct histogram inequalities excluded',count,'seconds',time.monotonic()-t,flush=True)
