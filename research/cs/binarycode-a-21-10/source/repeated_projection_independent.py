# Exact sparse column excess covariance + row mode-count matching, no precision issues.
from itertools import product,combinations_with_replacement
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json,sys
minO=int(sys.argv[1]) if len(sys.argv)>1 else 18
P=[(10,10,18),(10,12,18),(10,14,18),(10,16,16),(12,12,18)]
V=[(-1,-1,-1),(-1,1,1),(1,-1,1),(1,1,-1)];Sv=V+[tuple(-a for a in v) for v in V]
E=[(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
Z=(0,)*6
@lru_cache(None)
def changes(types,L):
 if L==0:return {Z}
 out=set()
 for z in [1,-1,2,-2]:
  c=2*z*z-z
  if c>L:continue
  for x in changes(types,L-c):
   for y in types:out.add(tuple(a+z*b for a,b in zip(x,y)))
 return out
@lru_cache(None)
def bytrace(types,L):
 d={}
 for x in changes(types,L):d.setdefault(sum(x[:3]),[]).append(x)
 return d

def comps(s,k):
 if k==1:yield (s,);return
 for i in range(s+1):
  for t in comps(s-i,k-1):yield (i,)+t
@lru_cache(None)
def triple_off(t):
 return [(a+b-c-d,a-b+c-d,a-b-c+d) for a,b,c,d in comps(t,4)]
def rowmode(r,cv,T):
 if any(x<0 or x>20 for x in r[:3]):return False
 B=20-cv[0]
 for t0 in range(cv[0]+1):
  A=3*t0+2*B-T
  if A<0 or A>B:continue
  x2=[r[j]-t0-B+cv[j+1]+A for j in range(3)]
  if any(x%2 or x<0 or x>2*cv[j+1] for j,x in enumerate(x2)):continue
  x=[u//2 for u in x2];b=[cv[j+1]-x[j] for j in range(3)]
  if any(all(abs(r[k+3]-u[k])<=b[j] and (r[k+3]-u[k]-b[j])%2==0 for k,j in enumerate((2,1,0))) for u in triple_off(t0)):return True
 return False
for aa,bb,cc in P:
 n11=(aa+bb-cc)//2;n=[21-aa-bb+n11,n11,aa-n11,bb-n11];assert sum(n)==21
 H=[[21,21-2*aa,21-2*bb],[21-2*aa,21,21-2*cc],[21-2*bb,21-2*cc,21]];H2=[[sum(H[i][k]*H[k][j] for k in range(3)) for j in range(3)]for i in range(3)]
 es=sum((d-10)//2 for d in (aa,bb,cc));qs=sum(((d-10)//2)**2 for d in (aa,bb,cc));states=json.loads(Path(f'a21-binary-code/experiments/repeated-independent-aggregate-{aa}-{bb}-{cc}.json').read_text());tests=0;statePass=0;summary=Counter();survivors=[]
 for os,U,W in states:
  O=sum(os)
  if O<minO:continue
  tests+=1;T=(60-U)//2;S=330-W//2+es;Q=730-W//2+qs;L=2*Q-S-1155
  counts=os+[n[i]-os[i] for i in range(4)];types=set()
  for i,j in combinations_with_replacement(range(8),2):
   if True:types.add(tuple((Sv[i][a]*Sv[j][b]+Sv[i][b]*Sv[j][a])//2 for a,b in E))
  types=tuple(sorted(types));Xsum=[sum((2*os[j]-n[j])*V[j][i] for j in range(4)) for i in range(3)];passState=False
  for add in comps((20-O)//2,4):
   cv=[os[i]+2*add[i] for i in range(4)];assert sum(cv)==20
   if any(cv[i] and not n[i] for i in range(4)):continue
   num=[44*H[i][j]-2*sum(cv[g]*V[g][i]*V[g][j] for g in range(4))-H2[i][j]-Xsum[i]*Xsum[j] for i,j in E]
   if any(x%8 for x in num):continue
   base=[x//8 for x in num];targetDelta=T-sum(base[:3]);delta=bytrace(types,L).get(targetDelta,());summary['delta']+=len(delta)
   for d in delta:
    r=[a+b for a,b in zip(base,d)]
    if not rowmode(r,cv,T):continue
    summary['modeMatch']+=1;passState=True;survivors.append((O,os,U,W,cv,r,L));
  if passState:statePass+=1;summary['O'+str(O)]+=1
 print((aa,bb,cc),'states',tests,'pass',statePass,'summary',dict(summary),flush=True)
 Path(f'a21-binary-code/experiments/repeated-independent-projection-survivors-{aa}-{bb}-{cc}-O{minO}.json').write_text(json.dumps(survivors))
