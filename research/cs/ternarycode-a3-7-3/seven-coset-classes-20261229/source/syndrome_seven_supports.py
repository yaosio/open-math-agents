"""Exact projective seven-column set classification; affine six-syndrome
supports quotient for every H geometry. No search for code yet."""
from itertools import combinations,product
from collections import Counter
import numpy as np,json,time
F=list(product(range(3),repeat=3));V=np.array(F,dtype=np.int64);N=lambda a:tuple(int(x)*next(int(y) for y in a if y)%3 for x in a)
P=sorted({N(x) for x in V[1:]});ix={x:i for i,x in enumerate(P)}
GL=[];PM=[]
for a,b,c in product(F[1:],repeat=3):
 A=np.array([a,b,c]).T;M=V@A.T%3
 if len(set(map(tuple,M)))!=27:continue
 GL.append(M);PM.append([ix[N(np.array(x)@A.T%3)] for x in P])
assert len(GL)==11232;GL=np.array(GL);PM=np.array(PM,dtype=int)
U={sum(1<<i for i in q) for q in combinations(range(13),7)};out=[];t=time.monotonic()
while U:
 m=min(U);q=[i for i in range(13) if m>>i&1];O=set(map(int,np.sum(1<<PM[:,q],axis=1)));assert O<=U;U-=O
 stab=GL[np.sum(1<<PM[:,q],axis=1)==m];assert len(stab)*len(O)==11232
 out.append(dict(cols=q,orbit=len(O),stab=len(stab)));print('H class',q,'orbit',len(O),'linear stab',len(stab),flush=True)
assert sum(x['orbit'] for x in out)==1716;print('total H classes',len(out),flush=True)
json.dump(out,open('/tmp/a373-syndrome-column-classes.json','w'))
# Enumerate all six-point support masks up to affine stabilizer, exact partition.
ALL=sorted(sum(1<<i for i in q) for q in combinations(range(27),7));R=[]
for h,r in enumerate(out):
 q=r['cols'];H=np.array([P[i] for i in q]);m=sum(1<<i for i in q);stab=GL[np.sum(1<<PM[:,q],axis=1)==m]
 maps=np.concatenate([(g[None,:,:]+V[:,None,:])%3 for g in stab],axis=0)@np.array([9,3,1])
 U=set(ALL);rules=[];ball={0}|{int((d*x%3)@np.array([9,3,1])) for x in H for d in (1,2)}
 for m in ALL:
  if m not in U:continue
  j=[i for i in range(27) if m>>i&1];O=set(map(int,np.sum(1<<maps[:,j],axis=1)));assert O<=U;U-=O;T=V[j]
  B={tuple([0]*3)}
  for z in T[1:]-T[0]:B={tuple((np.array(x)+d*z)%3) for x in B for d in range(3)}
  rowmax=max(sum(int(((z-w)%3)@np.array([9,3,1])) in ball for w in T) for z in V)
  kind='nonspanning' if len(B)<27 else 'packing' if rowmax==6 else 'live'
  rules.append(dict(mask=m,T=T.tolist(),orbit=len(O),kind=kind,rowmax=rowmax))
 assert sum(x['orbit'] for x in rules)==len(ALL)
 R.append(dict(h=h,cols=q,stab=len(stab),supports=rules))
 print('H',h,'seven-set orbits',len(rules),'kinds',dict(Counter(x['kind'] for x in rules)),'secs',time.monotonic()-t,flush=True)
 json.dump(R,open('/tmp/a373-all-seven-syndrome-supports.json','w'))
print('total seven support families',sum(len(x['supports']) for x in R))
