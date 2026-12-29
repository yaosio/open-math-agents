"""Exact mod-9 Fourier norm lower bounds from actual pair arrays and cubic moments.
For each 6-support sign pair use expansion in d=omega-omega^2; d^2=-3,d^4=9.
All operations integers; a 9x9 residue table gives minimal Eisenstein norm.
"""
import numpy as np,json,glob
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict,Counter
P=Path('../scratch-cache');E=list(combinations(range(7),2));I={e:i for i,e in enumerate(E)};T=list(combinations(range(7),3));J={e:i for i,e in enumerate(T)}
S=[];sg=[]
for o in range(7):
 v=[i for i in range(7) if i!=o]
 for x in product((1,-1),repeat=5):
  q=[0]*7
  for i,a in zip(v,(1,)+x):q[i]=a
  sg.append(q);S.append([i for i,z in enumerate(q) if z])
sign=np.array(sg,np.int16);sup=(sign!=0).astype(np.int16);sp=np.array([sign[:,i]*sign[:,j] for i,j in E],np.int16).T;st=np.array([sign[:,i]*sign[:,j]*sign[:,k] for i,j,k in T],np.int16).T
N=np.full((9,9),999,np.int16)
for x,y in product(range(-8,9),repeat=2):N[x%9,y%9]=min(N[x%9,y%9],x*x-x*y+y*y)
assert N.max()<=48
# center and orientation are already normalized by atlas generator
from functools import lru_cache
@lru_cache(None)
def dec(id):return np.array([12-(id>>(2*k)&3) for k in range(9)],np.int16).reshape(3,3)
def residue(singles,pm,cub):
 zero=np.array([r[0] for r in singles],np.int16);diff=np.array([r[1]-r[2] for r in singles],np.int16)
 q=np.array([n[1,1]+n[2,2]-n[1,2]-n[2,1] for n in pm],np.int16);sz=np.zeros((7,7),np.int16)
 for (i,j),n in zip(E,pm):sz[i,j]=n[1,0]-n[2,0];sz[j,i]=n[0,1]-n[0,2]
 A=(100-3*(sup@zero)-3*(sp@q))%9;B=(-sign@diff+3*np.sum(sign*(sup@sz.T),axis=1))%9
 C=(B[None,:]+3*np.asarray(cub,np.int16).reshape(-1,35)@st.T)%9
 return (A[None,:]+C)%9,(2*C)%9
# Independent random actual indicator check of residue identity.
rng=np.random.default_rng(9)
for z in range(10):
 W=np.array(list(product(range(3),repeat=7)),np.int16)[rng.choice(2187,100,replace=False)];W=(W-W.sum(axis=0))%3
 single=[np.bincount(W[:,i],minlength=3) for i in range(7)];pm=[np.bincount(3*W[:,i]+W[:,j],minlength=9).reshape(3,3) for i,j in E];cub=[int(np.sum(W[:,i]*W[:,j]*W[:,k]))%3 for i,j,k in T]
 x,y=residue(single,pm,[cub]);proj=W@sign.T%3;c0=(proj==0).sum(axis=0);c1=(proj==1).sum(axis=0);c2=(proj==2).sum(axis=0);assert np.array_equal(x[0],(c0-c2)%9) and np.array_equal(y[0],(c1-c2)%9)
print('random exact residues verified',flush=True)
atlas=defaultdict(set)
for l in (P/'balanced-triple-full-marginals.txt').read_text().splitlines():
 a,b,c,x,y,z,g=map(int,l.split());atlas[a,b,c,x,y,z].add(g)
for fname in glob.glob(str(P/'triple-pair-consistency-*.json')):
 d=json.load(open(fname));p=d['p'];goal=d['F6'];best=99999;total=passed=0;ex=[]
 for ids,q in d['examples']:
  pm=[dec(x) for x in ids];singles=[None]*7
  for (i,j),n in zip(E,pm):singles[i]=n.sum(axis=1);singles[j]=n.sum(axis=0)
  cs=[]
  for t in T:cs.append(sorted(atlas[tuple([p[i] for i in t]+[ids[I[e]] for e in combinations(t,2)])]))
  cub=np.asarray(list(product(*cs)),np.int16);x,y=residue(singles,pm,cub);norm=N[x,y];assert np.all(norm%3==1)
  vals=np.sum((norm-1)//3,axis=1);best=min(best,int(vals.min()));total+=len(vals);ok=np.flatnonzero(vals<=goal);passed+=len(ok)
  for k in ok[:max(0,100-len(ex))]:ex.append((ids,cub[k].tolist(),int(vals[k])))
 print(p,d['F2'],goal,'pair+cubic',total,'minimum',best,'survivors',passed,flush=True)
 (P/('mod9-profile-'+str(p[0])+'-'+str(d['F2'])+'.json')).write_text(json.dumps({'p':p,'F2':d['F2'],'F6':goal,'total':total,'min':best,'passed':passed,'examples':ex}))
