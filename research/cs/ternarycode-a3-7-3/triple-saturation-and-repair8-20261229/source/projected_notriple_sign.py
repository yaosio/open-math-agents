"""Exact no-full-triple constraints in a two-erased-coordinate projection model.
Supports 1,2,3 in projected space correspond to full triples changing 2,1,0 erased digits.
"""
from itertools import product,combinations,permutations
from pathlib import Path
import sys,json
F=list(product(range(3),repeat=5));ix={w:i for i,w in enumerate(F)}
def lines5():
 L=[set() for _ in range(4)]
 for k in (1,2,3):
  for cc in combinations(range(5),k):
   for signs in product((1,2),repeat=k-1):
    v=[0]*5
    for j,a in zip(cc,(1,)+signs):v[j]=a
    for x in F:
     q=tuple(sorted(ix[tuple((a+t*b)%3 for a,b in zip(x,v))] for t in range(3)));L[k].add(q)
 return L
def add_model():
 tag='four-A';mf=Path(f'/tmp/a373-global-projected-{tag}-edge-master.cnf');sf=Path(f'/tmp/a373-global-projected-{tag}-sign.cnf');L=lines5()
 m=mf.read_text().splitlines();h=m[0].split();ca=[' '.join(str(-i-2) for i in q)+' 0' for q in L[1]]
 mp=mf.with_name(mf.name.replace('edge-master','notriple-master'));mp.write_text(f'p cnf {h[2]} {int(h[3])+len(ca)}\n'+'\n'.join(m[1:]+ca)+'\n')
 f=sf.read_text().splitlines();h=f[0].split();C=[];Y=lambda i,k,v:245+6*i+3*k+v
 for q in L[1]:C.append(tuple(-i-2 for i in q))
 for q in L[2]:
  for c in range(2):
   for a in range(3):
    for p in permutations(range(3)):
     C.append(tuple(-Y(i,c,a) for i in q)+tuple(-Y(i,1-c,t) for i,t in zip(q,p)))
 for q in L[3]:
  for a,b in product(range(3),repeat=2):C.append(tuple(-Y(i,0,a) for i in q)+tuple(-Y(i,1,b) for i in q))
 sp=sf.with_name(sf.name.replace('sign','notriple-sign'));sp.write_text(f'p cnf {h[2]} {int(h[3])+len(C)}\n'+'\n'.join(f[1:]+[' '.join(map(str,q))+' 0' for q in C])+'\n')
 print('projected full lines by support',[len(l) for l in L],'master extra',len(ca),'sign extra',len(C),flush=True)
if __name__=='__main__':add_model()
