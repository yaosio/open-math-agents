import json,sys,subprocess,time,hashlib,itertools
from pathlib import Path
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix,vstack
base=Path(sys.argv[1]);cad=sys.argv[2];trim=sys.argv[3];lim=int(sys.argv[4]);iterations=int(sys.argv[5])
j=json.load(open(str(base)+'.slots'));cats=j['cats'];slots=j['slots']
R={};D={};xs=[]
for c,x,sg in slots:
 R[x]=(c,len(D.get(c,[])));D.setdefault(c,[]).append(x);xs.append(x)
ix={x:i for i,x in enumerate(xs)};lookup={(tuple(p),u):i for i,(p,u,s,t) in enumerate(cats)}
z=np.load(str(base)+'.master.npz');A0=coo_matrix((z['v'],(z['r'],z['c'])),shape=tuple(z['shape'])).tocsr();L0=z['lb'];U0=z['ub'];N=A0.shape[1]
txt=Path(str(base)+'.sign.cnf').read_text().splitlines();sn=int(txt[0].split()[2]);sc=txt[1:]
rng=np.random.default_rng(29);known=set();records=[]
def write(p,n,c):p.write_text(f'p cnf {n} {len(c)}\n'+'\n'.join(c)+'\n')
def vals(p):return {int(x) for l in p.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if x!='0'}
def permute(core):
 out=set()
 for a in itertools.permutations(range(3)):
  for b in itertools.permutations(range(4)):
   for swap in [False,True]:
    cs=[]
    for x in core:
     j,k=R[x];p,u,*_=cats[j];q=tuple((1-p[i])%3 if swap else p[i] for i in a)
     v=sum(1<<b[i] for i in range(4) if u>>i&1)
     cs.append(D[lookup[q,v]][k])
    out.add(tuple(sorted(cs)))
 return out
prior=Path(str(base).replace('-more-','-')+'.manifest.json')
if prior.exists():
 for rec in json.load(open(prior)):known.update(permute(rec['core']))
 print('reused',len(known),'prior cuts',flush=True)
for it in range(iterations):
 t=time.monotonic()
 if known:
  q=list(known);row=[];col=[]
  for i,cl in enumerate(q):
   row.extend([i]*len(cl));col.extend(ix[x] for x in cl)
  Q=coo_matrix((np.ones(len(row)),(row,col)),shape=(len(q),N)).tocsr()
  A=vstack([A0,Q]);L=np.r_[L0,np.full(len(q),-np.inf)];U=np.r_[U0,[len(cl)-1 for cl in q]]
 else:A=A0;L=L0;U=U0
 # random occupancy objective; favor first slot of each category over repetition.
 cost=np.zeros(N);cost[:len(xs)]=0
 r=milp(cost,integrality=np.ones(N),bounds=Bounds(0,1),constraints=LinearConstraint(A,L,U),options={'time_limit':lim,'mip_rel_gap':.2})
 mt=time.monotonic()-t
 if r.x is None:print('MASTER no candidate',r.message,round(mt,3),flush=True);break
 b=np.rint(r.x).astype(int);assert np.all(A@b>=L-1e-6) and np.all(A@b<=U+1e-6)
 sel=sorted(x for i,x in enumerate(xs) if b[i]);assert len(sel)==98
 fn=Path(str(base)+f'.sub-{it}.cnf');out=fn.with_suffix('.out');proof=fn.with_suffix('.drat');log=fn.with_suffix('.verify');co=fn.with_suffix('.core')
 write(fn,sn,sc+[f'{x} 0' for x in sel]+[f'{-x} 0' for x in xs if x not in sel]);t=time.monotonic()
 with out.open('w') as o:rc=subprocess.run([cad,'-q','-t',str(lim),str(fn),str(proof)],stdout=o).returncode
 st=time.monotonic()-t
 if rc==10:
  ass=vals(out);W=[(0,)*7,(1,1,1,0,0,0,0)]
  for j,x,sg in slots:
   if x not in sel:continue
   p,u,*_=cats[j];w=list(p)+[0]*4
   for i,l in sg.items():w[int(i)+3]=2 if l in ass else 1
   W.append(tuple(w))
  assert len(set(W))==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in itertools.combinations(W,2))
  Path(str(base)+'.ANSWER').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n')
  print('100 WORDS independently verified',it,flush=True);break
 elif rc==20:
  t=time.monotonic()
  with log.open('w') as o:subprocess.run([trim,str(fn),str(proof),'-c',str(co)],stdout=o,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in log.read_text()
  unit={int(l.split()[0]) for l in co.read_text().splitlines()[1:] if len(l.split())==2}
  core=sorted(set(sel)&unit);assert core
  new=permute(core)-known;assert new;known.update(new)
  records.append(dict(iteration=it,selected=sel,core=core,cnf=hashlib.sha256(fn.read_bytes()).hexdigest(),proof=hashlib.sha256(proof.read_bytes()).hexdigest()))
  Path(str(base)+'.manifest.json').write_text(json.dumps(records,indent=2)+'\n')
  print(it,'master',round(mt,3),'sign',round(st,3),'check',round(time.monotonic()-t,3),'core',len(core),'new cuts',len(new),'total',len(known),flush=True)
 else:print('sign UNKNOWN',it,round(st,3),flush=True);break
