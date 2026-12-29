"""Exact projected recoloring of Cameron-Lyons examples; one deletion, two additions."""
from projection2_pruned_swap import *
from fixed_projected_coloring import build as fixed
from mixed_projection_extension import run
if __name__=='__main__':
 cad=sys.argv[1];trim=sys.argv[2];lim=int(sys.argv[3]);data=[];G=json.load(open('/tmp/a373-mixed-proj-isometry.json'));rank=dict((i,n) for n,i in json.load(open('/tmp/a373-mixed-proj-swap-ranking.json')))
 lines=open('/tmp/a373-cameron-examples100.txt').read().splitlines()
 for g in sorted(G,key=lambda g:rank[g[0]]):
  k=g[0];W5=sorted({tuple(map(int,w[3:])) for w in lines[k].split()});W=[(0,0)+w for w in W5];P={ix[w] for w in W5}
  f=Path(f'/tmp/a373-mixed-proj-{k}-99.cnf');C,YY=fixed(W5);C.dump(f);r99,v99,t99,o=run(f,cad,trim,6);print(k,'99 fixed',r99,v99,round(t99,4),'class',g,flush=True)
  f=Path(f'/tmp/a373-mixed-proj-{k}-swap1.cnf');nv,ncl,X,Y=build(W,(0,1),1,f);rc,ok,sec,o=run(f,cad,trim,lim);print(k,'swap1',rc,ok,round(sec,4),'class',g,flush=True)
  if rc==10:
   M={int(z) for l in o.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};A=[]
   for i,p in enumerate(F):
    if X[i] not in M:continue
    s=tuple(next(t for t in range(3) if Y[i][j][t] in M) for j in range(2));A.append(s+p)
   assert len(A)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(A,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER verified',flush=True);break
  data.append(dict(seed=k,equiv=g,fixed99=r99,fixed99verified=v99,fixed99sec=t99,swap=rc,verified=ok,sec=sec));json.dump(data,open('/tmp/a373-mixed-proj-repair-manifest.json','w'),indent=2)
