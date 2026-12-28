"""Helper's targeted open-edge column generation; heuristic separation
only, not a width enumeration or certificate of termination."""
import numpy as np, random, json, sys
from scipy.optimize import linprog
D=28; B=120; rng=random.Random(19); rows=[]; paths=[]; S=set()
def tr(w,z):
 s=''; r=z
 for b in w:
  if b=='2': r=(r+1)%3
  else: s+='0'*((int(b)-r)%3)+str(int(b)+1); r=0
 return s,r
def row(path):
 R=np.zeros(2*D,dtype=int)
 for i,(_,z,t,v) in enumerate(path):
  if z: R[2*i+z-1]+=1
  if t: R[2*i+t-1]-=1
 return tuple(R)
def beam(W,lam=.15):
 c=lambda i,z,t:(W[2*i+z-1] if z else 0)-(W[2*i+t-1] if t else 0)
 Dct={'0':(0.,[])}; best=None
 for i in range(D):
  N={}
  for w,(cost,path) in Dct.items():
   if set(w)<=set('2'):
    z=min(range(3),key=lambda z:c(i,z,(z+len(w))%3)); t=(z+len(w))%3
    s=cost+c(i,z,t); p=path+[(w,z,t,'')]
    if best is None or s<best[0]: best=(s,p)
    continue
   for z in range(3):
    v,t=tr(w,z); s=cost+c(i,z,t); opts=[v]
    if len(v)<=24: opts.extend(v[:j]+'000'+v[j:] for j in range(len(v)) if j==0 or v[j-1]!='0')
    for vv in opts:
     if len(vv)>45: continue
     if vv not in N or s<N[vv][0]: N[vv]=(s,path+[(w,z,t,vv)])
  if not N: break
  top=sorted(N.items(),key=lambda x:x[1][0]+lam*len(x[0]))[:B]; short=sorted(N.items(),key=lambda x:(len(x[0]),x[1][0]))[:B//4]; Dct=dict(top+short)
  if i==D-1:
   for w,(cost,path) in Dct.items():
    if set(w)<=set('2') and (best is None or cost<best[0]): best=(cost,path)
 return best
def add(path):
 opts=[path]; w,z,t,v=path[-1]
 if set(w)<=set('2') and not v: opts=[path[:-1]+[(w,z,(z+len(w))%3,'')] for z in range(3)]
 change=False
 for p in opts:
  r=row(p)
  if r not in S: S.add(r); rows.append(r); paths.append(p); change=True
 return change
if __name__=='__main__':
 for _ in range(5):
  a=beam(np.array([rng.uniform(-1,1) for _ in range(2*D)]),.4)
  if a:add(a[1])
 W=None
 for it in range(120):
  A=np.array(rows);lp=linprog(np.ones(4*D),A_ub=np.concatenate([-A,A],axis=1),b_ub=-np.ones(len(A)),bounds=(0,None),method='highs')
  if not lp.success: print('INFEASIBLE');break
  W=lp.x[:2*D]-lp.x[2*D:]
  for lam in [.18,.05,.6]:
   a=beam(W,lam)
   if a and a[0]<.999999 and add(a[1]):break
  else:break
 print(it,len(rows),W)
 json.dump({'D':D,'rows':rows,'paths':paths,'weights':W.tolist() if W is not None else None},open(sys.argv[1] if len(sys.argv)>1 else 'additive_rank_probe_results.json','w'),default=int)
