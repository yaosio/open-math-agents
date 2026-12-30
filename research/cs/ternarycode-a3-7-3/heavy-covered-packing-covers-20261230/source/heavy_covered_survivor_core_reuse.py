"""Learn reusable exact U-only assumption obstructions from residual leaf pools.
Core clauses are reused only after independent DRAT replay of the actual master + core units.
"""
from itertools import product,combinations
from pathlib import Path
from cnf_counter import CNF
from subprocess import Popen,PIPE,run
import sys,time,json
P=list(product(range(3),repeat=3));V=list(product(range(3),repeat=4));hd=lambda a,b:sum(x!=y for x,y in zip(a,b));H=[0,4,8];U=[p for p in P if all(hd(p,P[h])>=2 for h in H)]
E=[(i,j) for i,j in combinations(range(12),2) if hd(U[i],U[j])==1];C=CNF(0);X={(p,v):C.var() for p in range(12) for v in range(81)}
us=[]
for i in range(12):
 a=[X[i,j] for j in range(81)];C.atmost(a,6);us.append([C.count(a,k) for k in range(1,7)])
C.exact_groups(us,56);ec={e:C.merge_unary(us[e[0]],us[e[1]],12) for e in E}
for (i,a),(j,b) in combinations(X,2):
 if hd(U[i],U[j])+hd(V[a],V[b])<3:C.add(-X[i,a],-X[j,b])
base=Path('/tmp/a373-heavy-covered-core-master.cnf');C.dump(base);slots=Path('/tmp/a373-heavy-covered-core-slots');slots.write_text(' '.join(map(str,X.values())));dummy=Path('/tmp/a373-heavy-covered-core-dummy');dummy.write_text('p cnf 1 0\n');p=Popen(['/tmp/a373-incremental-phase',str(base),str(dummy),str(slots)],stdin=PIPE,stdout=PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
masterbase=base.read_text().split('\n',1)[1];cadical='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';drat='/tmp/drat-trim/drat-trim'
B=sys.argv[3];ids=set(int(l.split()[1]) for l in Path(sys.argv[2]).read_text().splitlines() if l.startswith('SURV3 '));cores=[];done=skip=checked=cap=0
for l in Path(sys.argv[1]).read_text().splitlines():
 if not l.startswith('SURV '):continue
 s=l.split();n=int(s[1]);
 if n not in ids:continue
 masks=[(int(x)<<64)|int(y) for x,y in (v.split(':') for v in s[5:17])];assert s[17]=='caps' and s[30]=='edges';cx=list(map(int,s[18:30]));pc=list(map(int,s[31:]));S=set(-X[i,j] for i in range(12) for j in range(81) if not masks[i]>>j&1)
 # include actual cap bounds, and all weaker bounds to make core reuse monotone.
 for i,k in enumerate(cx):S.update(-x for x in us[i][k:])
 for e,k in zip(E,pc):S.update(-x for x in ec[e][k:])
 done+=1
 if any(q<=S for q in cores):skip+=1;print(B,n,'core-reused',flush=True);continue
 t=time.monotonic();A=sorted(S);p.stdin.write(f'MA 30 {len(A)} '+' '.join(map(str,A))+'\n');p.stdin.flush();r=list(map(int,p.stdout.readline().split()));print(B,n,'rc',r[0],'sec',time.monotonic()-t,'core',len(r)-1,flush=True)
 if r[0]==10:
  print('U witness unverified extension; stop and reconstruct full O assignment',B,n,flush=True);break
 if r[0]!=20:cap+=1;continue
 q=set(r[1:]);assert q<=S and q
 path=Path(f'/tmp/a373-heavy-covered-core-{B}-{n}.cnf');proof=path.with_suffix('.drat');path.write_text(f'p cnf {C.n} {len(C.C)+len(q)}\n'+masterbase+''.join(f'{v} 0\n' for v in sorted(q)))
 r=run([cadical,'-t','30',str(path),str(proof)],capture_output=True,text=True);v=run([drat,str(path),str(proof)],capture_output=True,text=True) if r.returncode==20 else None
 if not v or v.returncode!=0 or 's VERIFIED' not in v.stdout:cap+=1;print('core not verified',B,n,r.returncode,flush=True);continue
 checked+=1;cores.append(q);Path(f'/tmp/a373-heavy-covered-core-{B}-{n}.json').write_text(json.dumps(sorted(q)));print('VERIFIED',B,n,'core',len(q),'cumulative',checked,'skip',skip,flush=True)
 # proof is reproducible; retain core, result, proof under /tmp for later archive.
 if len(sys.argv)>4 and done>=int(sys.argv[4]):break
print('END',B,done,'checked',checked,'reused',skip,'cap',cap,flush=True);p.stdin.write('Q\n');p.stdin.flush();p.wait()
