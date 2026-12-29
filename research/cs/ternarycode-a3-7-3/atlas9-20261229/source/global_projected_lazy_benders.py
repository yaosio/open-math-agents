"""Unrestricted projected support/color decomposition, with verified local anchor-core lifting."""
from global_projected_model import *
from fixed_projected_coloring import build as fixed
import random
if __name__=='__main__':
 cad=sys.argv[1];trim=sys.argv[2];lim=int(sys.argv[3]);iters=int(sys.argv[4]);X=list(range(2,245));P=list(range(243))
 p=subprocess.Popen(['/tmp/a373-incremental-phase','/tmp/a373-global-projected-lazy-master.cnf','/tmp/a373-global-projected-lazy-sign.cnf','/tmp/a373-global-projected.slots'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 def cmd(s):
  p.stdin.write(s+'\n');p.stdin.flush();return list(map(int,p.stdout.readline().split()))
 def add(C):
  if not C:return
  p.stdin.write('ADD '+str(len(C))+'\n'+'\n'.join(' '.join(str(-X[x]) for x in q if x!=0)+' 0' for q in C)+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
 # Normalize valid seed projection pair to origin and 10000. Only soft phase hints.
 seeds=[]
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  for name in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
   W=[tuple(map(int,l)) for l in tar.extractfile(name).read().decode().splitlines() if len(l)==7]
   for er in [(0,1),(0,2),(0,4)]:
    Q={tuple(w[j] for j in range(7) if j not in er) for w in W};V={ix[w] for w in Q}
    e=next((a,b) for a in sorted(V) if len(N[a]&V)>=2 for b in sorted(N[a]&V));a,b=e
    A0=FF[a];B0=FF[b];c=int(np.flatnonzero(A0!=B0)[0]);perm=[c]+[j for j in range(5) if j!=c];v=(np.array(sorted(Q))-A0)%3;v[:,c]=(v[:,c]*(int(B0[c])-int(A0[c])))%3
    seeds.append(set(map(int,v[:,perm]@weights)));assert {0,81}<=seeds[-1]
 known=set();records=[];t0=time.monotonic()
 atlas=[]
 for k in [6,7,8,9]:
  ff=f'/tmp/a373-connected-atlas-k{k}-cuts.json';atlas.extend(sum(1<<x for x in q) for q in json.load(open(ff)))
 print('loaded exact atlas',len(atlas),flush=True)
 signchecks=0
 def unpack(z):
  q=[]
  while z:
   b=z&-z;z-=b;q.append(b.bit_length()-1)
  return tuple(q)
 for it in range(iters):
  if it%5==0:
   q=seeds[(it//5)%len(seeds)];p.stdin.write('P M '+str(len(X))+' '+' '.join(str(x if k in q else -x) for k,x in enumerate(X))+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
  t=time.monotonic();rc,*sel=cmd('M '+str(lim));mt=time.monotonic()-t
  if rc!=10:print('master',rc,'iteration',it,'seconds',mt,flush=True);break
  assert len(sel)==100
  ss=sum(1<<(x-2) for x in sel);t=time.monotonic();hits=[unpack(a) for a in atlas if a&ss==a];scan=time.monotonic()-t
  if hits:
   new=set(hits)-known;assert new;known|=new;add(sorted(new));print(it,'master',round(mt,3),'atlas violations',len(new),'scan',round(scan,3),'total',len(known),flush=True);continue
  signchecks+=1;t=time.monotonic();rc,*q=cmd('S '+str(lim)+' '+str(len(sel))+' '+' '.join(map(str,sel)));st=time.monotonic()-t
  if rc==10:
   vals=set(q);W=[]
   for a in sel:
    k=a-2;ss=tuple(next(t for t in range(3) if 245+6*k+3*c+t in vals) for c in range(2));W.append(F[k]+ss)
   assert len(W)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(W,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True);break
  if rc!=20:print('sign capped',it,st,flush=True);break
  assert set(q)<=set(sel) and q
  q=sorted(set(q)|{2,83});orig=len(q);t=time.monotonic();tries=0
  for x in list(q):
   if x in [2,83] or x not in q or tries>=18 or time.monotonic()-t>1.5:continue
   a=[v for v in q if v!=x];rc,*b=cmd('S 1 '+str(len(a))+' '+' '.join(map(str,a)));tries+=1
   if rc==20:q=sorted(set(b)|{2,83})
  C0,Y0=fixed([F[x-2] for x in q]);cf=Path(f'/tmp/a373-global-lazy-core-{it}.cnf');C0.dump(cf);rc,ok,sec,o=run(cf,cad,trim,lim)
  if rc!=20 or not ok:print('independent core cap',it,rc,flush=True);break
  allnew=anchored_orbit([x-2 for x in q])-known
  # Sample bounded batch, always include the exact failed core; every lifted clause is valid.
  nc={tuple(x-2 for x in q)};nc|=set(random.Random(20261229+it).sample(sorted(allnew),min(20000,len(allnew))));nc-=known
  if not nc:print('no novel cut',it,flush=True);break
  known|=nc;add(sorted(nc));records.append(dict(iteration=it,selected=[x-2 for x in sel],core=[x-2 for x in q],verified=True,new=len(nc),total=len(known)))
  print(it,'master',round(mt,3),'sign',round(st,3),'core',orig,'->',len(q),'cert',round(sec,3),'new',len(nc),'total',len(known),flush=True)
  json.dump(records,open('/tmp/a373-global-projected-lazy-benders-manifest.json','w'),indent=2)
 p.stdin.write('Q\n');p.stdin.flush();p.wait();print('total literal sign checks',signchecks,'cores',len(records),'atlas clauses',len(known),'time',time.monotonic()-t0,flush=True)
