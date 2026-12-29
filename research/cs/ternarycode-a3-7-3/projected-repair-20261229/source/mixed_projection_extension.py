"""Use Cameron-Lyons's published mixed-code examples as projected seed sets, not as ternary solutions."""
from projection2_ball_swap import *
from projected_ball_prune import N,B
def color3(P,fn):
 C=CNF(0);A={i:[C.var() for _ in range(3)] for i in sorted(P)};edge=None
 for r in A.values():
  C.add(*r)
  for x,y in combinations(r,2):C.add(-x,-y)
 for i,j in combinations(sorted(P),2):
  if j in N[i]:
   if edge is None:edge=i,j
   for k in range(3):C.add(-A[i][k],-A[j][k])
 if edge:
  i,j=edge;C.add(A[i][0]);C.add(A[j][1])
 C.dump(fn);return C
def run(f,cad,trim,lim):
 p=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify');t=time.monotonic()
 with o.open('w') as out:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(p)],stdout=out).returncode
 sec=time.monotonic()-t;ok=False
 if rc==20:
  with v.open('w') as out:subprocess.run([trim,str(f),str(p)],stdout=out,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in v.read_text();ok=True
 return rc,ok,sec,o
if __name__=='__main__':
 cad=sys.argv[1];trim=sys.argv[2];lim=int(sys.argv[3]);data=[]
 for k,l in enumerate(open('/tmp/a373-cameron-examples100.txt')):
  mixed=l.split();assert len(mixed)==100 and all(sum(a!=b for a,b in zip(u,v))>=3 for u,v in combinations(mixed,2))
  W5=sorted({tuple(map(int,w[3:])) for w in mixed});assert len(W5)==99;W=[(0,0)+w for w in W5];P={ix[w] for w in W5};bb=[len(P&b) for b in B];nn=[len(P&n) for n in N]
  allowed=[x for x in range(243) if x not in P and all(bb[c]+1<=9 for c in B[x]) and nn[x]<=4 and all(nn[y]<4 for y in N[x]&P)]
  f=Path(f'/tmp/a373-mixed-proj-{k}-3color.cnf');C=color3(P,f);rc,ok,sec,o=run(f,cad,trim,5)
  print(k,'3-color',rc,ok,sec,'allowed additions',len(allowed),flush=True)
  row=dict(seed=k,allowed=len(allowed),color3=rc,color3verified=ok,color3sec=sec)
  if rc==20:
   data.append(row);continue
  f=Path(f'/tmp/a373-mixed-proj-{k}-extend.cnf');nv,ncl,X,Y=build(W,(0,1),0,f)
  txt=f.read_text().splitlines();cc=[str(-X[a])+' 0' for a in range(243) if a not in P and a not in allowed]
  f.write_text(f'p cnf {nv} {ncl+len(cc)}\n'+'\n'.join(txt[1:]+cc)+'\n')
  rc,ok,sec,o=run(f,cad,trim,lim);print(k,'ext',rc,ok,sec,flush=True);row.update(extension=rc,verified=ok,sec=sec)
  if rc==10:
   M={int(z) for l in o.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};A=[]
   for i,p in enumerate(F):
    if X[i] not in M:continue
    s=tuple(next(t for t in range(3) if Y[i][j][t] in M) for j in range(2));A.append(s+p)
   assert len(A)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(A,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER verified',flush=True);break
  data.append(row);json.dump(data,open('/tmp/a373-mixed-proj-manifest.json','w'),indent=2)
