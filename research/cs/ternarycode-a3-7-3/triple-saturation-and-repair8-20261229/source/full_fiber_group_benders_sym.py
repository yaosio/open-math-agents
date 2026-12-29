"""Master over deleted original groups and final tail counts; exact literal core solver."""
from full_fiber_group_master import *
from collections import defaultdict
def signbuild(A,grp):
 C=CNF(0);D=[C.var() for _ in range(33)];Z=[[C.var() for _ in range(3)] for i in range(81)]
 FF=list(product(range(3),repeat=7));X={w:C.var() for w in FF}
 for w,g in zip(A,grp):C.add(-D[int(g)],X[tuple(w)])
 for i,tail in enumerate(T):
  q=[X[p+tail] for p in P];C.atmost(q,3)
  for k,z in enumerate(Z[i],1):
   v=C.count(q,k);C.add(-z,v);C.add(z,-v)
 B=defaultdict(list)
 for w,x in X.items():
  B[w].append(x)
  for j in range(7):
   for a in range(3):
    if a!=w[j]:B[w[:j]+(a,)+w[j+1:]].append(x)
 pairs=set()
 for q in B.values():pairs.update(tuple(sorted((-a,-b))) for a,b in combinations(q,2))
 for a,b in pairs:C.add(a,b)
 return C,X,D,Z
if __name__=='__main__':
 lo,hi=map(int,sys.argv[1:3]);seed,cad,trim,lim,iters=sys.argv[3:];lim=int(lim);iters=int(iters)
 for name,cc,A,blocks,grp in prepare():
  if seed not in name:continue
  mf=Path(f'/tmp/a373-fiber-group-master-{name}-{lo}-{hi}.cnf')
  if not mf.exists():mf=build(name,A,blocks,grp,lo,hi)
  C,X,D,Z=signbuild(A,grp);sf=mf.with_name(mf.name.replace('master','sign'));C.dump(sf);sl=mf.with_suffix('.slots');sl.write_text(' '.join(map(str,D+[x for row in Z for x in row]))+'\n')
  print('sign vars',C.n,'clauses',len(C.C),flush=True);ss=sf.read_text().splitlines();nv=int(ss[0].split()[2]);sc=ss[1:]
  p=subprocess.Popen(['/tmp/a373-incremental-phase',str(mf),str(sf),str(sl)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
  def cmd(s):
   p.stdin.write(s+'\n');p.stdin.flush();return list(map(int,p.stdout.readline().split()))
  def solve(q,t):
   return cmd('S '+str(t)+' '+str(len(q))+' '+' '.join(map(str,q)))
  J=json.load(open(f'/tmp/a373-fiber-autos-{name}.json'))
  iD={d:i for i,d in enumerate(D)};iZ={z:(i,k) for i,row in enumerate(Z) for k,z in enumerate(row)};known=set()
  def add(q):
   P=set()
   for gm,tm in J['maps']:
    Q=[]
    for x in q:
     if x in iD:Q.append(D[gm[iD[x]]])
     else:
      i,k=iZ[x];Q.append(-Z[tm[i]][k])
    P.add(tuple(sorted(Q)))
   P-=known
   if not P:return 0
   known.update(P);p.stdin.write('ADD '+str(len(P))+'\n'+'\n'.join(' '.join(map(str,Q))+' 0' for Q in sorted(P))+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK';return len(P)
  records=[];old=Path(f'/tmp/a373-fiber-group-benders-{name}-8-12.json')
  if old.exists():
   for r in json.load(old.open()):
    if r['verified']:add(r['core'])
  t0=time.monotonic();xi={x:w for w,x in X.items()};zmap={x:(i,k+1) for i,row in enumerate(Z) for k,x in enumerate(row)}
  for it in range(iters):
   t=time.monotonic();rc,*sel=cmd('M '+str(lim));mt=time.monotonic()-t
   if rc!=10:print('master',rc,it,mt,flush=True);break
   S=set(sel);keep=[d for d in D if d not in S];sizes={i:max([k+1 for k,z in enumerate(row) if z in S],default=0) for i,row in enumerate(Z)};assert sum(sizes.values())==100
   ass=keep+[Z[i][n-1] for i,n in sizes.items() if n];t=time.monotonic();rc,*q=solve(ass,lim);st=time.monotonic()-t
   if rc==10:
    vals=set(q);G=defaultdict(list)
    for x in vals&xi.keys():G[ti[xi[x][3:]]].append(xi[x])
    W=[]
    for i,n in sizes.items():W.extend(sorted(G[i])[:n])
    assert len(W)==100 and all(hd(a,b)>=3 for a,b in combinations(W,2))
    Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True);break
   if rc!=20:print('sign cap',it,st,flush=True);break
   assert q and set(q)<=set(ass);orig=len(q)
   tt=time.monotonic()
   for j,x in enumerate(list(q)):
    if j>=12 or time.monotonic()-tt>1.5 or x not in q:continue
    a=[z for z in q if z!=x];rc,*new=solve(a,1)
    if rc==20:q=sorted(set(new))
   f=mf.with_name(mf.stem+f'-core-{it}.cnf');f.write_text(f'p cnf {nv} {len(sc)+len(q)}\n'+'\n'.join(sc+[f'{x} 0' for x in q])+'\n');pr=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify');t=time.monotonic()
   with o.open('w') as a:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(pr)],stdout=a).returncode
   if rc!=20:print('independent cap',it,rc,flush=True);break
   with v.open('w') as a:subprocess.run([trim,str(f),str(pr)],stdout=a,stderr=subprocess.STDOUT)
   assert 's VERIFIED' in v.read_text();new=add(q);records.append(dict(it=it,deletions=33-len(keep),core=q,verified=True,master=mt,sign=st,cert=time.monotonic()-t))
   print(it,'deletions',33-len(keep),'master',round(mt,3),'sign',round(st,3),'core',orig,'->',len(q),'cert',round(records[-1]['cert'],3),'lifted',new,'total',len(known),flush=True);json.dump(records,open(f'/tmp/a373-fiber-group-benders-sym-{name}-{lo}-{hi}.json','w'))
  p.stdin.write('Q\n');p.stdin.flush();p.wait();print('total',len(records),'seconds',time.monotonic()-t0,flush=True)
