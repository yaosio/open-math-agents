"""Systematic global occupancy pruning via exact threshold cores, tail isometry lifting."""
from tail_fiber_master import *
import numpy as np,tarfile,random
from mixed_projection_extension import run
if __name__=='__main__':
 cap=int(sys.argv[1]);mins=None if sys.argv[2]=='None' else int(sys.argv[2]);maxs=None if sys.argv[3]=='None' else int(sys.argv[3]);cad=sys.argv[4];trim=sys.argv[5];lim=int(sys.argv[6]);iters=int(sys.argv[7]);tag=f'cap{cap}-{mins}-{maxs}'
 J=json.load(open(f'/tmp/a373-tail-{tag}-map.json'));Z=J['Z'];X={tuple(w):x for w,x in J['X']};xi={x:w for w,x in X.items()};zi={x:(i,k) for i,row in enumerate(Z) for k,x in enumerate(row)};mf=Path(f'/tmp/a373-tail-{tag}-star-master.cnf');sf=Path(f'/tmp/a373-tail-{tag}-sign.cnf');ss=sf.read_text().splitlines();nv=int(ss[0].split()[2]);sc=ss[1:]
 p=subprocess.Popen(['/tmp/a373-incremental-phase',str(mf),str(sf),f'/tmp/a373-tail-{tag}.slots'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 def cmd(s):
  p.stdin.write(s+'\n');p.stdin.flush();return list(map(int,p.stdout.readline().split()))
 def add(Q):
  if not Q:return
  p.stdin.write('ADD '+str(len(Q))+'\n'+'\n'.join(' '.join(str(-x) for x in q)+' 0' for q in Q)+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
 # 384 exact tail-coordinate+sign symmetries of anchor tail0.
 G=[]
 for pp in permutations(range(4)):
  for ss in product([1,2],repeat=4):G.append([ti[tuple(y[j]*s%3 for j,s in zip(pp,ss))] for y in T])
 def expand(q):
  # Only maximal threshold per fiber is needed, preserving implicit predecessors.
  d={}
  for x in q:
   i,k=zi[x];d[i]=max(d.get(i,-1),k)
  return {tuple(sorted(Z[g[i]][k] for i,k in d.items())) for g in G}
 known=set();records=[];t0=time.monotonic();seeds=[]
 if cap==3:
  with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
   for name in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
    W=[tuple(map(int,l)) for l in tar.extractfile(name).read().decode().splitlines() if len(l)==7]
    for cc in combinations(range(7),3):
     perm=list(cc)+[j for j in range(7) if j not in cc];L=[tuple(w[j] for j in perm) for w in W];D=defaultdict(list)
     for w in L:D[w[3:]].append(w[:3])
     if sum(len(q)==3 for q in D.values())<20:continue
     a=next(y for y,w in D.items() if len(w)==3);Q={ti[tuple((x-y)%3 for x,y in zip(b,a))]:len(w) for b,w in D.items()}
     seeds.append({Z[i][k] for i,n in Q.items() for k in range(n)})
 for it in range(iters):
  if seeds and it%5==0:
   B=seeds[(it//5)%len(seeds)];arr=[x if x in B else -x for row in Z for x in row];p.stdin.write('P M '+str(len(arr))+' '+' '.join(map(str,arr))+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
  t=time.monotonic();rc,*sel=cmd('M '+str(lim));mt=time.monotonic()-t
  if rc!=10:print('master',rc,'iteration',it,'seconds',mt,flush=True);break
  assert len(sel)==100;t=time.monotonic();rc,*q=cmd('S '+str(lim)+' '+str(len(sel))+' '+' '.join(map(str,sel)));st=time.monotonic()-t
  if rc==10:
   vals=set(q);G0=defaultdict(list)
   for x in vals&xi.keys():G0[ti[xi[x][3:]]].append(xi[x])
   d=defaultdict(int)
   for x in sel:i,k=zi[x];d[i]=max(d[i],k+1)
   W=[]
   for i,n in d.items():
    a=sorted(G0[i]);assert len(a)>=n
    if i==0:assert len(a)==cap
    W+=a[:n]
   assert len(W)==100 and all(hd(a,b)>=3 for a,b in combinations(W,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True);break
  if rc!=20:print('sign capped',it,st,flush=True);break
  assert q and set(q)<=set(sel);orig=len(q);q=sorted(set(q));t=time.monotonic()
  # Compress threshold ancestors, then minimize with a few positive-only assumption queries.
  D={}
  for x in q:i,k=zi[x];D[i]=max(D.get(i,-1),k)
  q=[Z[i][k] for i,k in sorted(D.items())]
  for j,x in enumerate(list(q)):
   if j>=15 or time.monotonic()-t>2 or x not in q:continue
   a=[z for z in q if z!=x];rc,*b=cmd('S 1 '+str(len(a))+' '+' '.join(map(str,a)))
   if rc==20:q=sorted(set(b))
  # Independent positive-only core DRAT replay. No absent assumptions.
  f=Path(f'/tmp/a373-tail-{tag}-star-core-{it}.cnf');f.write_text(f'p cnf {nv} {len(sc)+len(q)}\n'+'\n'.join(sc+[f'{x} 0' for x in q])+'\n');pr=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify')
  t=time.monotonic()
  with o.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(pr)],stdout=z).returncode
  if rc!=20:print('core independent cap',it,rc,flush=True);break
  with v.open('w') as z:subprocess.run([trim,str(f),str(pr)],stdout=z,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in v.read_text();ct=time.monotonic()-t
  new=expand(q)-known
  if not new:print('no new cut',it,flush=True);break
  known|=new;add(sorted(new));records.append(dict(iteration=it,selected=sel,core=q,new=len(new),total=len(known),verified=True))
  print(it,'master',round(mt,3),'sign',round(st,3),'core',orig,'->',len(q),'cert',round(ct,3),'new',len(new),'total',len(known),flush=True);json.dump(records,open(f'/tmp/a373-tail-{tag}-star-manifest.json','w'),indent=2)
 p.stdin.write('Q\n');p.stdin.flush();p.wait();print('total',len(records),'time',time.monotonic()-t0,flush=True)
