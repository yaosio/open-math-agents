# Exact sparse column excess covariance + row mode-count matching, no precision issues.
from itertools import product,combinations_with_replacement
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json,sys
minO=int(sys.argv[1]) if len(sys.argv)>1 else 18
P=[(10,14,18),(10,16,16),(12,12,18)]
V=[(-1,1,1),(1,-1,1),(1,1,-1)];Sv=V+[tuple(-a for a in v) for v in V]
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

def comps(s):
 for i in range(s+1):
  for j in range(s-i+1):yield (i,j,s-i-j)
for aa,bb,cc in P:
 n11=(aa+bb-cc)//2;n=[n11,aa-n11,bb-n11];assert sum(n)==21
 H=[[21,21-2*aa,21-2*bb],[21-2*aa,21,21-2*cc],[21-2*bb,21-2*cc,21]];H2=[[sum(H[i][k]*H[k][j] for k in range(3)) for j in range(3)]for i in range(3)]
 es=sum((d-10)//2 for d in (aa,bb,cc));qs=sum(((d-10)//2)**2 for d in (aa,bb,cc));states=json.loads(Path(f'a21-binary-code/experiments/repeated-aggregate-{aa}-{bb}-{cc}.json').read_text());tests=0;statePass=0;summary=Counter();survivors=[]
 for os,U,W in states:
  assert os[0]==0;O=sum(os);os=os[1:]
  if O<minO:continue
  tests+=1;T=(60-U)//2;S=330-W//2+es;Q=730-W//2+qs;L=2*Q-S-1155;A=40-T
  if A<0 or A>20:continue
  counts=os+[n[i]-os[i] for i in range(3)];types=set()
  for i,j in combinations_with_replacement(range(6),2):
   if counts[i] and counts[j] and (i!=j or counts[i]>=2):types.add(tuple((Sv[i][a]*Sv[j][b]+Sv[i][b]*Sv[j][a])//2 for a,b in E))
  types=tuple(sorted(types));Xsum=[sum((2*os[j]-n[j])*V[j][i] for j in range(3)) for i in range(3)];passState=False
  for add in comps((20-O)//2):
   cv=[os[i]+2*add[i] for i in range(3)];assert sum(cv)==20
   num=[44*H[i][j]-2*sum(cv[g]*V[g][i]*V[g][j] for g in range(3))-H2[i][j]-Xsum[i]*Xsum[j] for i,j in E]
   if any(x%8 for x in num):continue
   base=[x//8 for x in num];targetDelta=T-sum(base[:3]);delta=bytrace(types,L).get(targetDelta,());summary['delta']+=len(delta)
   for d in delta:
    r=[a+b for a,b in zip(base,d)];x2=[r[j]-20+cv[j]+A for j in range(3)]
    if any(r[j]<0 or r[j]>20 or x%2 or x<0 or x>2*cv[j] for j,x in enumerate(x2)):continue
    x=[u//2 for u in x2];b=[cv[j]-x[j] for j in range(3)]
    if any(abs(r[k+3])>b[j] or (r[k+3]-b[j])%2 for k,j in enumerate((2,1,0))):continue
    summary['modeMatch']+=1;passState=True;survivors.append((O,os,U,W,cv,r,L));
  if passState:statePass+=1;summary['O'+str(O)]+=1
 print((aa,bb,cc),'states',tests,'pass',statePass,'summary',dict(summary),flush=True)
 Path(f'a21-binary-code/experiments/repeated-projection-mode-survivors-{aa}-{bb}-{cc}-O{minO}.json').write_text(json.dumps(survivors))
