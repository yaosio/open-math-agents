from global_projected_model import *
from projected_dense3_filter import match as densematch
from itertools import permutations
from fixed_projected_notriple import build as fixed
from direct_four_anchor import norm_hints
from four_anchor_theorem import A as FA,B0 as FB
import random
def fixed_anchors(Q,W0):
 C=CNF(0);Y={i:[[C.var() for _ in range(3)] for _ in range(2)] for i in Q}
 for i,y in Y.items():
  for c in y:
   C.add(*c)
   for a,b in combinations(c,2):C.add(-a,-b)
 for i,j in combinations(Q,2):
  d=sum(a!=b for a,b in zip(F[i],F[j]))
  if d==1:
   for c in range(2):
    for t in range(3):C.add(-Y[i][c][t],-Y[j][c][t])
  if d==2:
   for a,b in product(range(3),repeat=2):C.add(-Y[i][0][a],-Y[j][0][a],-Y[i][1][b],-Y[j][1][b])
 for w in W0:
  i=ix[w[2:]];assert i in Y
  for c in range(2):C.add(Y[i][c][w[c]])
 return C
if __name__=='__main__':
 kind,cad,trim,lim,iters=sys.argv[1:];lim=int(lim);iters=int(iters);tag=f'five-{kind}'
 J=json.load(open(f'/tmp/a373-global-projected-five-{kind}-anchors.json'));A0=set(J['pids']);W0=[tuple(w) for w in J['words']]
 X=list(range(2,245));P=list(range(243))
 p=subprocess.Popen(['/tmp/a373-incremental-phase',f'/tmp/a373-global-projected-{tag}-dense3-master.cnf',f'/tmp/a373-global-projected-{tag}-sign.cnf','/tmp/a373-global-projected.slots'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 def cmd(s):
  p.stdin.write(s+'\n');p.stdin.flush();return list(map(int,p.stdout.readline().split()))
 def add(C):
  if not C:return
  p.stdin.write('ADD '+str(len(C))+'\n'+'\n'.join(' '.join(str(-X[x]) for x in q if x not in A0)+' 0' for q in C)+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
 # Exact subgroup of isometries fixing all projected anchors; only unanchored axes permute/flip.
 G=[]
 for pp in permutations(range(5)):
  for ss in product([1,2],repeat=5):
   if not all(tuple(F[a][j]*s%3 for j,s in zip(pp,ss))==F[a] for a in A0):continue
   G.append([ix[tuple(y[j]*s%3 for j,s in zip(pp,ss))] for y in F])
 assert G
 seeds=[]
 known=set();records=[];t0=time.monotonic()
 matcher=subprocess.Popen(['/tmp/a373-projected-core-homomorphism','2000'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
 hits=0;densehits=0
 old=Path(f'/tmp/a373-global-projected-{tag}-benders-manifest.json')
 if old.exists():
  for r in json.loads(old.read_text()):
   Q=r['core'];allnew=(anchored_orbit(Q) if r['global_core'] else {tuple(sorted(g[x] for x in Q)) for g in G})-known
   nc={tuple(Q)}|set(random.Random(20261229+r['iteration']).sample(sorted(allnew),min(20000,len(allnew))));nc-=known
   known|=nc;add(sorted(nc))
 extra=Path(f'/tmp/a373-global-projected-{tag}-abstract-benders-manifest.json')
 if extra.exists():
  for r in json.loads(extra.read_text()):
   Q=r['core'];allnew=(anchored_orbit(Q) if r['global_core'] else {tuple(sorted(g[x] for x in Q)) for g in G})-known
   nc={tuple(Q)}|set(random.Random(20261229+r['iteration']).sample(sorted(allnew),min(20000,len(allnew))));nc-=known
   known|=nc;add(sorted(nc))
 print('loaded prior cuts',len(known),flush=True)
 for it in range(iters):
  if seeds and it%5==0:
   q=seeds[(it//5)%len(seeds)];p.stdin.write('P M '+str(len(X))+' '+' '.join(str(x if k in q else -x) for k,x in enumerate(X))+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
  t=time.monotonic();rc,*sel=cmd('M '+str(lim));mt=time.monotonic()-t
  if rc!=10:print('master',rc,'iteration',it,'seconds',mt,flush=True);break
  assert len(sel)==100
  t=time.monotonic();denses=densematch([x-2 for x in sel]);dt=time.monotonic()-t
  if denses:
   cs=set();checked=[]
   for Q in denses:
    cf=Path(f'/tmp/a373-global-{tag}-dense3-lift-{it}-{len(checked)}.cnf');C0,Y0=fixed([F[x] for x in Q]);C0.dump(cf);rc,ok,sec,o=run(cf,cad,trim,lim);assert rc==20 and ok
    allnew=anchored_orbit(Q)-known-cs
    # Add all orientations for <= 30000; else sample a substantive subset.
    nc={tuple(Q)}|set(random.Random(20261229+it).sample(sorted(allnew),min(30000,len(allnew))));nc-=known|cs
    cs|=nc;checked.append(Q)
   assert cs;known|=cs;add(sorted(cs));densehits+=1;records.append(dict(iteration=it,selected=[x-2 for x in sel],cores=checked,global_core=True,verified=True,dense3=True,new=len(cs),total=len(known)))
   print(it,'master',round(mt,3),'dense3',round(dt,5),'cores',len(checked),'min',len(checked[0]),'new',len(cs),'total',len(known),flush=True)
   json.dump(records,open(f'/tmp/a373-global-projected-{tag}-dense3-benders-manifest.json','w'),indent=2)
   continue
  t=time.monotonic();matcher.stdin.write('100 '+' '.join(str(x-2) for x in sel)+'\n');matcher.stdin.flush();matches=[]
  while True:
   l=matcher.stdout.readline().split()
   if not l:raise RuntimeError('matcher stopped')
   if l[0]=='case':break
   assert l[0]=='match';Q=list(map(int,l[4:]));assert len(Q)==int(l[3]) and set(Q)<=set(x-2 for x in sel);matches.append(Q)
  abstime=time.monotonic()-t
  if matches:
   Q=min(matches,key=len);cf=Path(f'/tmp/a373-global-{tag}-abstract-lift-{it}.cnf');C0,Y0=fixed([F[x] for x in Q]);C0.dump(cf);rc,ok,sec,o=run(cf,cad,trim,lim)
   assert rc==20 and ok, (rc,ok,Q)
   allnew=anchored_orbit(Q)-known
   nc={tuple(Q)}|set(random.Random(20261229+it).sample(sorted(allnew),min(20000,len(allnew))));nc-=known
   if not nc:raise RuntimeError('master violates learned cut')
   known|=nc;add(sorted(nc));hits+=1;records.append(dict(iteration=it,selected=[x-2 for x in sel],core=Q,global_core=True,verified=True,abstract=True,new=len(nc),total=len(known)))
   print(it,'master',round(mt,3),'abstract',round(abstime,3),'core',len(Q),'cert',round(sec,3),'new',len(nc),'total',len(known),flush=True)
   json.dump(records,open(f'/tmp/a373-global-projected-{tag}-dense3-benders-manifest.json','w'),indent=2)
   continue
  t=time.monotonic();rc,*q=cmd('S '+str(lim)+' '+str(len(sel))+' '+' '.join(map(str,sel)));st=time.monotonic()-t
  if rc==10:
   vals=set(q);W=[]
   for a in sel:
    k=a-2;ss=tuple(next(t for t in range(3) if 245+6*k+3*c+t in vals) for c in range(2));W.append(ss+F[k])
   assert len(W)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(W,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True);break
  if rc!=20:print('sign capped',it,st,flush=True);break
  anchors={a+2 for a in A0};q=sorted(set(q)|anchors);orig=len(q);t=time.monotonic();tries=0
  for x in list(q):
   if x in anchors or x not in q or tries>=18 or time.monotonic()-t>1.5:continue
   a=[v for v in q if v!=x];rc,*b=cmd('S 1 '+str(len(a))+' '+' '.join(map(str,a)));tries+=1
   if rc==20:q=sorted(set(b)|anchors)
  Q=[x-2 for x in q];cf=Path(f'/tmp/a373-global-{tag}-notriple-core-{it}.cnf');C0,Y0=fixed([F[x] for x in Q]);C0.dump(cf);rc,ok,sec,o=run(cf,cad,trim,lim)
  glob=rc==20 and ok
  if not glob:
   base=Path(f'/tmp/a373-global-projected-{tag}-sign.cnf').read_text().splitlines();h=base[0].split();cf.write_text(f'p cnf {h[2]} {int(h[3])+len(q)}\n'+'\n'.join(base[1:]+[f'{x} 0' for x in q])+'\n');rc,ok,sec,o=run(cf,cad,trim,lim)
   if rc!=20 or not ok:print('independent core cap',it,rc,flush=True);break
  allnew=(anchored_orbit(Q) if glob else {tuple(sorted(g[x] for x in Q)) for g in G})-known
  nc={tuple(Q)}|set(random.Random(20261229+it).sample(sorted(allnew),min(20000,len(allnew))));nc-=known
  if not nc:print('no novel cut',it,flush=True);break
  known|=nc;add(sorted(nc));records.append(dict(iteration=it,selected=[x-2 for x in sel],core=Q,global_core=glob,verified=True,new=len(nc),total=len(known)))
  print(it,'master',round(mt,3),'sign',round(st,3),'core',orig,'->',len(q),'cert',round(sec,3),'global',glob,'new',len(nc),'total',len(known),flush=True)
  json.dump(records,open(f'/tmp/a373-global-projected-{tag}-dense3-benders-manifest.json','w'),indent=2)
 p.stdin.write('Q\n');p.stdin.flush();p.wait();matcher.stdin.close();matcher.wait();print('total',len(records),'abstract hits',hits,'dense3 hits',densehits,time.monotonic()-t0,flush=True)
