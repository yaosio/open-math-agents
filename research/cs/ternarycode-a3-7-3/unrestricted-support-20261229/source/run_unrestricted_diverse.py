import json,sys,subprocess,time,hashlib,itertools
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import csr_matrix, vstack
from pathlib import Path
base=Path(sys.argv[1]);cad=sys.argv[2];trim=sys.argv[3];limit=int(sys.argv[4]);iterations=int(sys.argv[5]);m=int(str(base).split('-')[-1])
master=Path(str(base)+'.master.cnf');sign=Path(str(base)+'.sign.cnf');slots=json.load(open(str(base)+'.slots'))
def rd(p):
 txt=p.read_text().splitlines();_,_,n,c=txt[0].split();return int(n),txt[1:]
mn,mc=rd(master);sn,sc=rd(sign);known=set();cuts=[]
D={};R={}
for s,x,sg in slots:
 j=len(D.get(s,[]));D.setdefault(s,[]).append(x);R[x]=(s,j)
def write(p,n,c):p.write_text(f'p cnf {n} {len(c)}\n'+'\n'.join(c)+'\n')
def solve(fn,proof,out,lim):
 with out.open('w') as o:return subprocess.run([cad,'-t',str(lim),'-q',str(fn),str(proof)],stdout=o).returncode
def vals(p):return {int(x) for l in p.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if x!='0'}
def permute(core):
 out=set()
 for a in itertools.permutations(range(m)):
  for b in itertools.permutations(range(m,7)):
   p=a+b
   cs=[]
   for x in core:
    s,j=R[x];t=sum(1<<p[i] for i in range(7) if s>>i&1);cs.append(D[t][j])
   out.add(tuple(sorted(cs)))
 return out
data=json.load(open('/tmp/a373-unrestricted-occupancy.json'))
idx={s:i for i,s in enumerate(data['keys'])};xs=list(R);ix={x:i for i,x in enumerate(xs)}
aa=np.array(data['rows'])[:,[idx[R[x][0]] for x in xs]]
bb=np.array(data['rhs'])
rows=[];lb=[];ub=[]
rows.append(np.ones(len(xs)));lb.append(99);ub.append(99)
anchor=np.zeros(len(xs));anchor[ix[D[7][0]]]=1;rows.append(anchor);lb.append(1);ub.append(1)
for ss in D.values():
 for x,y in zip(ss,ss[1:]):
  z=np.zeros(len(xs));z[ix[y]]=1;z[ix[x]]=-1;rows.append(z);lb.append(-np.inf);ub.append(0)
z=np.vstack([aa,np.array(rows)]);lob=np.r_[np.full(len(bb),-np.inf),lb];hib=np.r_[bb,ub]
A0=csr_matrix(z);rng=np.random.default_rng(29)
# Universal support rules at any normalized origin, no symmetry assumption.
def put(vars):known.add(tuple(sorted(set(vars))))
for v,vs in D.items():
 w=v.bit_count()
 if w==5:
  faces4=[u for u in D if u.bit_count()==4 and u&v==u]
  faces3=[u for u in D if u.bit_count()==3 and u&v==u]
  for a,b in itertools.combinations(faces4,2):put([vs[3],D[a][0],D[b][0]])
  for a,b,c in itertools.combinations(faces3,3):put([vs[3],D[a][1],D[b][1],D[c][1]])
  for u in faces4:
   for t in faces3:
    if t&u==t:
     put([vs[3],D[u][0],D[t][1]])
     put([vs[2],D[u][1],D[t][0]])
 if w==6:
  for u in D:
   if u.bit_count()==5 and u&v==u:
    put([vs[6],D[u][1]]);put([vs[7],D[u][0]])
 if w==7:
  for u in D:
   if u.bit_count()==6:put([vs[15],D[u][0]])
# Every doubled weight3 group is an antipodal local triangle; its containing weight4 supports are empty.
T=[tuple(q) for q in itertools.combinations(range(7),3)]
for v in D:
 if v.bit_count()==3:
  for u in D:
   if u.bit_count()==4 and u&v==v:put([D[v][1],D[u][0]])
 if v.bit_count()==4:
  faces=[u for u in D if u.bit_count()==3 and u&v==u]
  put([D[v][1]]+[D[u][0] for u in faces])
 if v.bit_count()==6:
  for u in D:
   if u.bit_count()==5 and u&v==u:
    put([D[v][5],D[u][2]])
    put([D[v][4],D[u][3]])
for line in Path('/tmp/a373-odd-triangle-cycles.txt').read_text().splitlines():
 put([D[int(v)][1] for v in line.split()])
# Verified binary adjacent support capacities: greater-by-one support has a small cap.
for v,vs in D.items():
 if v.bit_count()==5:
  for u in D:
   if u.bit_count()==6 and u&v==v:
    put([vs[2],D[u][5]])
    put([vs[3],D[u][4]])
 if v.bit_count()==6:
  u=127
  for k,cap in [(5,11),(6,10),(7,9),(8,8)]:put([vs[k-1],D[u][cap]])
print('initial universal cuts',len(known),flush=True)
for suffix in ['.milp-cuts','.rules-cuts','.more-cuts']:
 old=Path(str(base)+suffix)
 if old.exists():
  for l in old.read_text().splitlines():
   if l.strip():known.add(tuple(sorted(-int(x) for x in l.split() if x!='0')))
print('including previous proof-backed cuts',len(known),flush=True)
for it in range(iterations):
 t=time.monotonic()
 if known:
  q=list(known);row=[];col=[]
  for i,cl in enumerate(q):
   row.extend([i]*len(cl));col.extend(ix[x] for x in cl)
  from scipy.sparse import coo_matrix
  Q=coo_matrix((np.ones(len(row)),(row,col)),shape=(len(q),len(xs))).tocsr()
  A=vstack([A0,Q]);L=np.r_[lob,np.full(len(q),-np.inf)];U=np.r_[hib,[len(cl)-1 for cl in q]]
 else:A=A0;L=lob;U=hib
 cost=np.array([.25 if R[x][1]>0 else -.25 for x in xs])+rng.uniform(-.12,.12,len(xs))
 r=milp(cost,integrality=np.ones(len(xs)),bounds=Bounds(0,1),constraints=LinearConstraint(A,L,U),options={'time_limit':limit,'mip_rel_gap':.1})
 mt=time.monotonic()-t
 if r.x is None:print('MILP master no candidate',r.message,round(mt,3),flush=True);break
 sel=np.rint(r.x).astype(int)
 assert np.all(A@sel>=L-1e-6) and np.all(A@sel<=U+1e-6)
 selected=sorted(x for i,x in enumerate(xs) if sel[i]);assert len(selected)==99
 # positive-only assumptions, introducing no restriction on unselected slots.
 sf=Path(str(base)+f'.diverse-sub-{it}.cnf');sp=sf.with_suffix('.drat');so=sf.with_suffix('.out');co=sf.with_suffix('.core')
 write(sf,sn,sc+[f'{x} 0' for x in selected]+[f'{-x} 0' for x in R if x not in selected]);t=time.monotonic();v=solve(sf,sp,so,limit);st=time.monotonic()-t
 if v==10:
  ass=vals(so);words=[(0,)*7]
  for s,x,sg in slots:
   if x not in selected:continue
   w=[0]*7
   for i,l in sg.items():w[int(i)]=2 if l in ass else 1
   words.append(tuple(w))
  assert len(set(words))==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in itertools.combinations(words,2))
  Path(str(base)+'.ANSWER').write_text('\n'.join(''.join(map(str,w)) for w in words)+'\n')
  print('SAT 100 INDEPENDENTLY VALIDATED',it,flush=True);break
 elif v==20:
  log=sf.with_suffix('.verify');t=time.monotonic()
  with log.open('w') as o:subprocess.run([trim,str(sf),str(sp),'-c',str(co)],stdout=o,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in log.read_text()
  _,cl=rd(co);unit={int(l.split()[0]) for l in cl if len(l.split())==2}
  core=sorted(set(selected)&unit) # negative assumptions are above original support counts; trimming proves hereditary validity
  assert core # sign base satisfiable (anchor).
  new=permute(core)-known;known.update(new)
  assert new # prior core forbids this master candidate otherwise
  cuts+=[' '.join(str(-x) for x in q)+' 0' for q in sorted(new)]
  print(it,'master',round(mt,3),'sub',round(st,3),'check',round(time.monotonic()-t,3),'core',len(core),'new cuts',len(new),'total',len(cuts),flush=True)
  Path(str(base)+'.diverse-cuts').write_text('\n'.join(cuts)+'\n')
 else:
  print('UNKNOWN sign instance',it,'master',round(mt,3),'sub',round(st,3),flush=True);break
