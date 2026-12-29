"""Exact category-preserving add-one search from verified 99-word seeds."""
import tarfile,json,sys,subprocess,time,itertools
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
base=Path(sys.argv[1]);cad=sys.argv[2];trim=sys.argv[3];archive=sys.argv[4]
data=json.load(open(str(base)+'.slots'));cats=data['cats'];slots=data['slots'];D={};R={}
for c,x,sg in slots:R[x]=(c,len(D.get(c,[])));D.setdefault(c,[]).append(x)
xs=list(R);ix={x:i for i,x in enumerate(xs)};lookup={(tuple(p),u):i for i,(p,u,s,t) in enumerate(cats)}
z=np.load(str(base)+'.master.npz');A=coo_matrix((z['v'],(z['r'],z['c'])),shape=tuple(z['shape'])).tocsc();L=z['lb'];U=z['ub'];N=A.shape[1]
keys=[s for s in range(128) if s.bit_count()>=3];bc={3:2,4:2,5:4,6:8,7:16}
G=[{},{}];n=len(xs)
for h in range(2):
 for s in keys:G[h][s]=list(range(n,n+bc[s.bit_count()]));n+=bc[s.bit_count()]
assert n==N
with tarfile.open(archive) as tar:
 names=[x for x in tar.getnames() if x.startswith('orbseed-') and x.endswith('.txt')]
 names+=sorted([x for x in tar.getnames() if x.startswith('neutral-') and x.endswith('.txt')])[:12]
 allseeds=[(name,tar.extractfile(name).read().decode()) for name in names]
txt=Path(str(base)+'.sign.cnf').read_text().splitlines();sn=int(txt[0].split()[2]);sc=txt[1:]
def decode(out,sel):
 ass={int(x) for l in out.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if x!='0'}
 W=[(0,)*7,(1,1,1,0,0,0,0)]
 for j,x,sg in slots:
  if x not in sel:continue
  p,u,*_=cats[j];w=list(p)+[0]*4
  for i,l in sg.items():w[int(i)+3]=2 if l in ass else 1
  W.append(tuple(w))
 assert len(set(W))==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in itertools.combinations(W,2));return W
patterns=set();cases=[];count=0;found=0
for name,raw in allseeds:
 W=np.array([list(map(int,l)) for l in raw.splitlines() if len(l)==7 and all(c in '012' for c in l)],dtype=int)
 if len(W)!=99:continue
 DD=np.count_nonzero(W[:,None]!=W[None,:],axis=-1);assert np.min(DD+100*np.eye(99))>=3
 deg=np.sum(DD==3,axis=1);edges=sorted([(int(deg[i]+deg[j]),i,j) for i,j in zip(*np.where(DD==3)) if deg[i]>=deg[j] and deg[i]>=14],reverse=True)
 for _,i,j in edges[:2]:
  q=np.flatnonzero(W[i]!=W[j]);r=np.flatnonzero(W[i]==W[j]);p=np.r_[q,r]
  V=(W-W[i])%3
  V=(V*np.where(V[j]==2,2,1))%3 # per-coordinate flips normalize anchor j
  V=V[:,p]
  assert tuple(V[i])==(0,)*7 and tuple(V[j])==(1,1,1,0,0,0,0)
  cc=np.zeros(len(cats),dtype=int)
  for l,v in enumerate(V):
   if l in (i,j):continue
   u=sum(1<<k for k,x in enumerate(v[3:]) if x!=0);cc[lookup[tuple(v[:3]),u]]+=1
  key=tuple(cc.tolist())
  if key in patterns:continue
  patterns.add(key)
  b=np.zeros(N,dtype=int)
  for l,k in enumerate(cc):
   assert k<=len(D[l]);b[[ix[x] for x in D[l][:k]]]=1
  gcount=[{s:int(s==7) for s in keys} for h in range(2)]
  for l,k in enumerate(cc):
   for h in range(2):gcount[h][cats[l][2+h]]+=int(k)
  for h in range(2):
   for s,k in gcount[h].items():assert k<=len(G[h][s]);b[G[h][s][:k]]=1
  v0=A@b;feas=0;local=[]
  for l,k in enumerate(cc):
   if k>=len(D[l]):continue
   s,t=cats[l][2:]
   if gcount[0][s]>=len(G[0][s]) or gcount[1][t]>=len(G[1][t]):continue
   delta=[ix[D[l][k]],G[0][s][gcount[0][s]],G[1][t][gcount[1][t]]]
   val=v0+np.asarray(A[:,delta].sum(axis=1)).ravel()
   if np.any(val<L) or np.any(val>U):continue
   sel=sorted([x for i,x in enumerate(xs) if b[i]]+[D[l][k]]);assert len(sel)==98
   feas+=1;cases.append((name,int(i),int(j),l,sel))
  print(name,'anchor degree',int(deg[i]),int(deg[j]),'admissible adds',feas,flush=True)
print('total distinct seed patterns',len(patterns),'admissible category adds',len(cases),flush=True)
# One existential CNF per seed pattern handles ALL admissible added categories at once.
from collections import defaultdict
groups=defaultdict(list)
for name,i,j,l,sel in cases:groups[name,i,j].append((l,set(sel)))
manifest=[]
for z,((name,i,j),Q) in enumerate(groups.items()):
 base_sel=set.intersection(*[x for l,x in Q]);union=set.union(*[x for l,x in Q]);options=sorted(union-base_sel)
 assert len(base_sel)==97 or len(options)==0 and len(base_sel)==98
 fn=Path(str(base)+f'.seedgroup-{z}.cnf');out=fn.with_suffix('.out');proof=fn.with_suffix('.drat');log=fn.with_suffix('.verify')
 cl=sc+[f'{x} 0' for x in sorted(base_sel)]+[f'{-x} 0' for x in xs if x not in union]
 if options:
  cl+=[' '.join(map(str,options))+' 0']+[f'{-x} {-y} 0' for x,y in itertools.combinations(options,2)]
 fn.write_text(f'p cnf {sn} {len(cl)}\n'+'\n'.join(cl)+'\n')
 t=time.monotonic()
 with out.open('w') as o:rc=subprocess.run([cad,'-q','-t','15',str(fn),str(proof)],stdout=o).returncode
 st=time.monotonic()-t
 if rc==10:
  ass={int(x) for l in out.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if x!='0'}
  sel=sorted(set(xs)&ass);assert len(sel)==98
  W=decode(out,sel);Path(str(base)+'.ANSWER').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('100-word independent witness!',name,flush=True);break
 if rc==20:
  with log.open('w') as o:subprocess.run([trim,str(fn),str(proof)],stdout=o,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in log.read_text();count+=len(Q)
  import hashlib
  manifest.append(dict(case=z,name=name,anchor=[i,j],base=sorted(base_sel),options=options,cnf=hashlib.sha256(fn.read_bytes()).hexdigest(),proof=hashlib.sha256(proof.read_bytes()).hexdigest()))
  Path(str(base)+'.seedgroups.json').write_text(json.dumps(manifest,indent=2)+'\n')
 print(z,name,'options',len(Q),'VERIFIED' if rc==20 else 'UNKNOWN','seconds',round(st,3),flush=True)
print('sign refutations',count,'of',len(cases),'via',len(groups),'grouped instances',flush=True)
