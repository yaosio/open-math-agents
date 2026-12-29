"""Proof-check fixed-deletion groups of projection orbits in their actual small union pools."""
from projection_union_search import *
from collections import defaultdict
if __name__=='__main__':
 name=sys.argv[1];coords=sys.argv[2];cad=sys.argv[3];trim=sys.argv[4];lim=int(sys.argv[5]);chunk=int(sys.argv[6])
 j=json.load(open(f'/tmp/a373-{name}-{coords}-full-swap-orbits.json'));P=set(j['P']);j['orbits']=json.load(open(f'/tmp/a373-{name}-{coords}-addcore-survivors.json'))['remaining'];G=defaultdict(list)
 for d,x,y,m in j['orbits']:G[d].append((d,x,y,m))
 todo=[]
 for d,g in sorted(G.items(),key=lambda e:len(e[1])):
  for k in range(0,len(g),chunk):todo.append(g[k:k+chunk])
 print('groups',len(todo),'orbits',len(j['orbits']),'patterns',sum(x[3] for x in j['orbits']),flush=True)
 results=[];covered=0;t0=time.monotonic();i=0
 while todo:
  g=todo.pop(0);d=g[0][0];assert all(r[0]==d for r in g);S=P-{d};H=sorted(S|{x for _,a,b,_ in g for x in (a,b)})
  C,X,Y=build_union(H)
  for x in S:C.add(X[x])
  v=[]
  for _,a,b,_ in g:
   z=C.var();C.add(-z,X[a]);C.add(-z,X[b]);v.append(z)
  C.add(*v)
  f=Path(f'/tmp/a373-{name}-{coords}-filteredgroup-{i}.cnf');C.dump(f);rc,ok,sec,o=run(f,cad,trim,lim)
  if rc==10:
   M={int(z) for l in o.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};A=[]
   for k in H:
    if X[k] not in M:continue
    s=tuple(next(t for t in range(3) if Y[k][j][t] in M) for j in range(2));A.append(F[k]+s)
   assert len(A)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(A,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER verified',flush=True);break
  if rc==20:covered+=sum(r[3] for r in g)
  elif len(g)>1:
   k=len(g)//2;todo.extend([g[:k],g[k:]])
  results.append(dict(group=i,patterns=g,status=rc,verified=ok,sec=sec,pool=len(H)))
  print(i,'size',len(g),'pool',len(H),rc,ok,round(sec,3),'covered',covered,'queue',len(todo),flush=True)
  json.dump(results,open(f'/tmp/a373-{name}-{coords}-filteredgroup-manifest.json','w'),indent=2);i+=1
  if time.monotonic()-t0>180:print('budget stop',len(todo),flush=True);break
 print('total coverage',covered,'time',time.monotonic()-t0,flush=True)
