"""Exact occupancy/color decomposition for aligned projection pools."""
from projection_union_search import *
from fixed_projected_coloring import build as fixed
from mixed_projection_core_hitting import optional
import random
if __name__=='__main__':
 i=int(sys.argv[1]);cad=sys.argv[2];trim=sys.argv[3];lim=int(sys.argv[4]);iters=int(sys.argv[5]);r=json.load(open('/tmp/a373-projection-union-align.json'))[i];P=r['union'];W=[F[k] for k in P];n=len(P);target=int(sys.argv[6]) if len(sys.argv)>6 else 100
 C,X=optional(W);s=Path(f'/tmp/a373-proj-union-{i}-sign.cnf');C.dump(s)
 M=CNF(0);A={k:M.var() for k in P};assert list(A.values())==X
 M.exact([-A[k] for k in P],n-target);Q=set(P)
 for c in range(243):
  nn=[A[j] for j in sorted(N[c]&Q)];bb=[A[j] for j in sorted(B[c]&Q)]
  if len(bb)>9:M.atmost(bb,9)
  if c in Q and len(nn)>4:M.add(-A[c],-M.count(nn,5))
 mf=Path(f'/tmp/a373-proj-union-{i}-target{target}-master.cnf');M.dump(mf);sl=Path(f'/tmp/a373-proj-union-{i}.slots');sl.write_text(' '.join(map(str,X))+'\n')
 old=json.load(open(f'/tmp/a373-proj-union-{i}-benders-manifest.json'));p=subprocess.Popen(['/tmp/a373-incremental-phase',str(mf),str(s),str(sl)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 inv={v:k for k,v in A.items()};records=[];cores=[];t0=time.monotonic()
 p.stdin.write('ADD '+str(len(old))+'\n'+'\n'.join(' '.join(str(-A[x]) for x in q['core'])+' 0' for q in old)+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK' 
 def cmd(s):
  p.stdin.write(s+'\n');p.stdin.flush();return list(map(int,p.stdout.readline().split()))
 for it in range(iters):
  if it%7==0:
   S=set(r['first'] if it%14==0 else r['second']);p.stdin.write('P M '+str(len(X))+' '+' '.join(str(v if k in S else -v) for k,v in A.items())+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
  t=time.monotonic();rc,*sel=cmd('M '+str(lim));mt=time.monotonic()-t
  if rc!=10:
   print('master',rc,'iteration',it,'time',mt,flush=True);break
  assert len(sel)==target;t=time.monotonic();rc,*q=cmd('S '+str(lim)+' '+str(len(sel))+' '+' '.join(map(str,sel)));st=time.monotonic()-t
  if rc==10:
   vals=set(q);out=[]
   for x in sel:
    k=inv[x];j=P.index(k);ss=tuple(next(t for t in range(3) if 2+n+6*j+3*c+t in vals) for c in range(2));out.append(F[k]+ss)
   assert len(out)==target and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(out,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in out)+'\n');print('ANSWER verified',flush=True);break
  if rc!=20:print('sign capped',it,st,flush=True);break
  assert q and set(q)<=set(sel)
  q=sorted(set(q));orig=len(q);t=time.monotonic();tries=0
  for x in list(q):
   if x not in q or tries>=18 or time.monotonic()-t>1.5:continue
   a=[v for v in q if v!=x];rc,*b=cmd('S 1 '+str(len(a))+' '+' '.join(map(str,a)));tries+=1
   if rc==20:q=sorted(set(b))
  C0,Y0=fixed([F[inv[x]] for x in q]);cf=Path(f'/tmp/a373-proj-union-{i}-target{target}-core-{it}.cnf');C0.dump(cf);rc,ok,sec,o=run(cf,cad,trim,lim)
  if rc!=20 or not ok:print('independent core cap',i,it,rc,flush=True);break
  p.stdin.write('ADD 1\n'+' '.join(str(-x) for x in q)+' 0\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
  records.append(dict(iteration=it,selected=[inv[x] for x in sel],core=[inv[x] for x in q],verified=ok,master=mt,sign=st,coresec=sec))
  print(it,'master',round(mt,4),'sign',round(st,4),'core',orig,'->',len(q),'cert',round(sec,4),flush=True)
  json.dump(records,open(f'/tmp/a373-proj-union-{i}-target{target}-benders-manifest.json','w'),indent=2)
 p.stdin.write('Q\n');p.stdin.flush();p.wait()
 print('total exact cores',len(records),'time',time.monotonic()-t0,flush=True)
 if rc==20 and len(records)<iters:
  # A true master UNSAT can be independently replayed with every verified no-good.
  # Distinguish from sign-core return code via original log; always attempt only if master no witness.
  pass
