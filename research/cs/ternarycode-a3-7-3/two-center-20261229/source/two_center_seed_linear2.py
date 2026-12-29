"""One category removed and two added, while every suffix sign may be reassigned."""
import json,sys,subprocess,time,itertools,hashlib
from pathlib import Path
from cnf_counter import CNF
base=Path(sys.argv[1]);cad=sys.argv[2];trim=sys.argv[3];limit=int(sys.argv[4])
j=json.load(open(str(base)+'.slots'));cats=j['cats'];slots=j['slots'];xs=[x for c,x,sg in slots]
txt=Path(str(base)+'.sign.cnf').read_text().splitlines();sn=int(txt[0].split()[2]);sc=txt[1:]
manifest=json.load(open(str(base)+'.seedgroups.json'))
for rec in manifest[:1]:
 keep=rec['base'];assert len(keep)==97;other=sorted(set(xs)-set(keep))
 C=CNF(sn)
 C.exact([-x for x in keep],2);C.exact(other,3)
 p=json.load(open('/tmp/a373-prune2-weighted-unions.json'));R=p['rem'];sing={int(x):int(m,16) for x,m in p['single'].items()};pairs={tuple(map(int,k.split(','))):int(m,16) for k,m in p['pair'].items()};un=int(p['union'],16)
 for x in set(other)-sing.keys():C.add(-x)
 for x,y in itertools.combinations(sorted(sing),2):
  if (x,y) not in pairs:C.add(-x,-y)
 # Exactly two deleted slots already; selectors identify deletion pairs.
 select={}
 for i,(a,b) in enumerate(R):
  if un>>i&1:
   x=C.var();select[i]=x;C.add(-x,-a);C.add(-x,-b)
 C.add(*select.values())
 def impose(prefix,mask):
  good=mask&un;bad=un^good
  if good.bit_count()<=bad.bit_count():
   C.add(*prefix,*[x for i,x in select.items() if good>>i&1])
  else:
   for i,x in select.items():
    if bad>>i&1:C.add(*prefix,-x)
 for x,m in sing.items():impose([-x],m)
 for (x,y),m in pairs.items():
  if min(m.bit_count(),(un^m).bit_count())<=80:impose([-x,-y],m)
 # Active slots after exact necessary support screens.
 active=set(keep)|set(sing)
 # Add guarded GF(2) equations from saturated triangles and 4-color cliques.
 import numpy as np
 p=np.array([cats[k][0] for k,x,g in slots]);sup=np.array([cats[k][1] for k,x,g in slots]);pc=np.array([i.bit_count() for i in range(16)])
 BB=np.count_nonzero(p[:,None]!=p[None,:],axis=-1)+pc[sup[:,None]|sup[None,:]]-3
 sig={x:{int(i):v for i,v in g.items()} for k,x,g in slots}
 ids=[i for i,x in enumerate(xs) if x in active];cache={}
 def parity_lit(lits,rhs):
  key=tuple(sorted(lits))
  if key not in cache:
   if not key:e=-C.true
   else:
    e=key[0]
    for b in key[1:]:
     z=C.var();C.add(-e,-b,-z);C.add(e,b,-z);C.add(-e,b,z);C.add(e,-b,z);e=z
   cache[key]=e
  e=cache[key];return e if rhs else -e
 nt=0;nk=0;nn=0;ng=set()
 for path in ['/tmp/a373-weighted-triangles.json','/tmp/a373-linear4-cuts.json','/tmp/a373-projection-k5-reduced.json']:
  for q in json.load(open(path)):
   q=tuple(q)
   if set(q)<=active and len(set(q)-set(keep))<=3 and q not in ng:
    C.add(*[-x for x in q]);ng.add(q);nn+=1
 for a,b in itertools.combinations(ids,2):
  if BB[a,b]<0:continue
  R=np.array([i for i in ids if i>b],dtype=int)
  sel=R[(BB[a,R]>=0)&(BB[b,R]>=0)&(pc[sup[a]&sup[b]&sup[R]]>0)&(BB[a,b]+BB[a,R]+BB[b,R]==pc[sup[a]&sup[b]&sup[R]])]
  for c in sel:
   q=[xs[a],xs[b],xs[c]]
   if len(set(q)-set(keep))>3:continue
   for i,j in [(a,b),(a,c),(b,c)]:
    if BB[i,j]==0:continue
    x,y=xs[i],xs[j];common=set(sig[x])&set(sig[y]);lits=[sig[x][k] for k in common]+[sig[y][k] for k in common]
    lit=parity_lit(lits,(len(common)-int(BB[i,j]))%2);C.add(*[-v for v in q],lit);nt+=1
 for q,masks in json.load(open('/tmp/a373-k4-parity.json')):
  if not set(q)<=active or len(set(q)-set(keep))>3:continue
  for m in masks:
   for i in range(4):
    if m>>i&1:
     lit=parity_lit([sig[x][i] for x in q],0);C.add(*[-x for x in q],lit);nk+=1
 print('guarded linear triangle equations',nt,'K4 equations',nk,'small no-goods',nn,'unique parity rows',len(cache),flush=True)
 print('domain-filtered 2-deletion model',C.n,'vars',len(C.C),'extra clauses',flush=True)
 cl=sc+[' '.join(map(str,q))+' 0' for q in C.C]
 fn=Path(str(base)+f".seedlinear2-{rec['case']}.cnf");out=fn.with_suffix('.out');proof=fn.with_suffix('.drat');log=fn.with_suffix('.verify')
 fn.write_text(f'p cnf {C.n} {len(cl)}\n'+'\n'.join(cl)+'\n')
 t=time.monotonic()
 with out.open('w') as o:rc=subprocess.run([cad,'-q','-t',str(limit),str(fn),str(proof)],stdout=o).returncode
 dt=time.monotonic()-t
 if rc==10:
  ass={int(x) for l in out.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if x!='0'}
  W=[(0,)*7,(1,1,1,0,0,0,0)]
  for j,x,sg in slots:
   if x not in ass:continue
   p,u,*_=cats[j];w=list(p)+[0]*4
   for i,l in sg.items():w[int(i)+3]=2 if l in ass else 1
   W.append(tuple(w))
  assert len(set(W))==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in itertools.combinations(W,2))
  Path(str(base)+'.ANSWER').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('100-word witness independently checked!',flush=True);break
 if rc==20:
  with log.open('w') as o:subprocess.run([trim,str(fn),str(proof)],stdout=o,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in log.read_text()
 print(rec['case'],rec['name'],'VERIFIED' if rc==20 else 'UNKNOWN','seconds',round(dt,3),flush=True)
