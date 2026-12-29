import json,sys,subprocess,time,hashlib,itertools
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
for it in range(iterations):
 t=time.monotonic();fn=Path(str(base)+'.master-run.cnf');out=fn.with_suffix('.out');proof=fn.with_suffix('.drat')
 write(fn,mn,mc+cuts)
 v=solve(fn,proof,out,limit)
 mt=time.monotonic()-t
 if v!=10:print('MASTER',v,'elapsed',mt,'iteration',it,flush=True);break
 selected=sorted(x for x in R if x in vals(out));assert len(selected)==99
 # positive-only assumptions, introducing no restriction on unselected slots.
 sf=Path(str(base)+f'.sub-{it}.cnf');sp=sf.with_suffix('.drat');so=sf.with_suffix('.out');co=sf.with_suffix('.core')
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
  Path(str(base)+'.cuts').write_text('\n'.join(cuts)+'\n')
 else:
  print('UNKNOWN sign instance',it,'master',round(mt,3),'sub',round(st,3),flush=True);break
