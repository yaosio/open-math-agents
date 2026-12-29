"""Exact orbit-group proof with independent DRAT; no assumption-based cut needed."""
from pathlib import Path
import json,sys,subprocess,time,collections
name=sys.argv[1];coords=sys.argv[2];cad=sys.argv[3];trim=sys.argv[4];lim=int(sys.argv[5]);groupsize=int(sys.argv[6])
j=json.load(open(f'/tmp/a373-{name}-{coords}-swap-orbits.json'));P=set(j['P'])
cnf=Path(f'/tmp/a373-projection2-pruned-swap1-{name}-{coords}.cnf');txt=cnf.read_text().splitlines();nv=int(txt[0].split()[2]);cl=txt[1:]
groups=collections.defaultdict(list)
for d,x,y,m in j['orbits']:groups[d].append((d,x,y,m))
sets=[]
for d,g in sorted(groups.items()):
 for s in range(0,len(g),groupsize):sets.append(g[s:s+groupsize])
print('groups',len(sets),'sizes',[len(g) for g in sets],flush=True)
todo=[];covered=0;t0=time.monotonic()
for i,g in enumerate(sets):
 # Same deletion in this group, so all old occupancy is pinned.
 d=g[0][0];assert all(r[0]==d for r in g);cc=[str(a+2 if a!=d else -a-2)+' 0' for a in sorted(P)]
 possible={x for _,a,b,_ in g for x in (a,b)}
 cc += [str(-x-2)+' 0' for x in sorted(set(range(243))-P-possible)]
 ss=[]
 for k,(d,x,y,m) in enumerate(g):
  z=nv+k+1;ss.append(z);cc+= [f'{-z} {x+2} 0',f'{-z} {y+2} 0']
 cc.append(' '.join(map(str,ss))+' 0')
 f=Path(f'/tmp/a373-{name}-{coords}-group-{i}.cnf');r=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify')
 f.write_text(f'p cnf {nv+len(ss)} {len(cl)+len(cc)}\n'+'\n'.join(cl+cc)+'\n')
 t=time.monotonic()
 with o.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(r)],stdout=z).returncode
 st=time.monotonic()-t;ok=False
 if rc==20:
  with v.open('w') as z:subprocess.run([trim,str(f),str(r)],stdout=z,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in v.read_text();ok=True;covered+=sum(q[3] for q in g)
 if rc==10:
  print('SAT possible, check',f,flush=True);break
 todo.append(dict(group=i,patterns=g,status=rc,verified=ok,seconds=st))
 print(i,len(g),rc,ok,round(st,3),'covered',covered,flush=True)
 json.dump(todo,open(f'/tmp/a373-{name}-{coords}-group-manifest.json','w'),indent=2)
print('total',covered,time.monotonic()-t0,flush=True)
