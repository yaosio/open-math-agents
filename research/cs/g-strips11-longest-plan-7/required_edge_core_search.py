from collections import deque
import subprocess,sys,time,random,json
from pathlib import Path
A=[tuple(map(int,l.split()))for l in Path(sys.argv[1]).read_text().splitlines() if l.strip()]
n=max(max(r)for r in A)//2+1;N=1<<n;L=int(sys.argv[2]);cap=int(sys.argv[3]);minimize=int(sys.argv[4]);rng=random.Random(518)
edges=[[(u^(1<<(e//2)), e)for e in range(2*n)if (u>>(e//2)&1)!=e%2 and any(ee==e and (u>>(p//2)&1)==p%2 for p,ee in A)]for u in range(N)]
rev=[[]for _ in range(N)]
for u,es in enumerate(edges):
 for v,e in es:rev[v].append((u,e))
def tree(g,back):
 Q=deque([g]);D={g:0};E=[]
 while Q:
  u=Q.popleft()
  for v,e in (rev if back else edges)[u]:
   if v in D:continue
   D[v]=D[u]+1;Q.append(v);E.append((v if back else u,e))
 return D,E
F,FE=tree(0,False);res=[];start=time.monotonic()
def check(g,E):
 Path('requirededge-pilot.edges').write_text(''.join(f'{u} {e}\n'for u,e in E))
 try:
  p=subprocess.run(['./edge_delete_requirededges',str(n),str(L),str(g),'requirededge-pilot.edges',str(cap),'1'],capture_output=True,text=True,check=True,timeout=10)
 except subprocess.TimeoutExpired:return 'UNKNOWN timeout'
 if 'FOUND' in p.stdout:
  print(p.stdout,flush=True);sys.exit(0)
 return p.stdout.splitlines()[-1]
for g in range(1,N):
 if g.bit_count()%2!=L%2 or F.get(g,N)<L:continue
 J,JE=tree(g,True); E=sorted(set(FE+JE));out=check(g,E)
 print('goal',g,'initial',len(E),out,'elapsed',time.monotonic()-start,flush=True)
 if not out.startswith('EXACT'):continue
 initial=len(E)
 if minimize:
  order=rng.sample(E,len(E))
  for edge in order:
   z=[e for e in E if e!=edge]
   if check(g,z).startswith('EXACT'):E=z
 print('core',g,'from',initial,'to',len(E),flush=True)
 res.append({'goal':g,'edges':E})
Path('required-edge-cores.json').write_text(json.dumps(res))
print('DONE',len(res),'exact cores',time.monotonic()-start,flush=True)
