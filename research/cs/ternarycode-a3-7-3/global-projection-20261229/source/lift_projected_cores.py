"""Lift verified hereditary local projection-coloring obstructions under all five-trit isometries."""
from projection_union_align import *
from projected_ball_prune import N,B
import sys,subprocess
i=int(sys.argv[1]);r=json.load(open('/tmp/a373-projection-union-align.json'))[i];P=r['union'];U=set(P);p=np.zeros(243,dtype=np.int8);p[P]=1;D={x:j for j,x in enumerate(P)}
inputs=[f'/tmp/a373-proj-union-{i}-benders-manifest.json',f'/tmp/a373-proj-union-{i}-target102-benders-manifest.json']
cores=sorted({tuple(sorted(q['core'])) for f in inputs for q in json.load(open(f)) if q['verified']},key=len)
allC=set();t=time.monotonic();manifest=[]
# If a larger core contains a smaller lifted one, it need not be added.
for j,c in enumerate(cores):
 if any(set(q)<=set(c) for q in allC):continue
 yp=M[:,np.array(c)]
 new=set()
 for off in range(0,len(M),128):
  a=T[:,yp[off:off+128]];ok=np.all(p[a],axis=2);aa=a[ok]
  for z in aa:new.add(tuple(sorted(map(int,z))))
 before=len(allC);allC|=new
 print(j,len(c),'placements',len(new),'added',len(allC)-before,'total',len(allC),flush=True);manifest.append(dict(core=c,placements=len(new),added=len(allC)-before))
print('total',len(allC),'seconds',time.monotonic()-t,flush=True)
json.dump(sorted(allC),open(f'/tmp/a373-proj-union-{i}-lifted-cores.json','w'));json.dump(manifest,open(f'/tmp/a373-proj-union-{i}-lifted-manifest.json','w'),indent=2)
C=[]
for c in range(243):
 z=B[c]&U;d=len(z)-9
 if d>0:assert d==1;C.append(z)
 if c in U:
  z=N[c]&U;d=len(z)-4
  if d>0:assert d==1;C.append(z|{c})
for k in [7,8,9]:
 Q=[sorted(D[v] for v in q) for q in C+list(allC)];data=f'{len(P)} {k} {len(Q)} 50000000\n'+'\n'.join(' '.join(map(str,[len(q)]+q)) for q in Q)+'\n'
 r=subprocess.run(['/tmp/a373-hitting-count'],input=data,text=True,capture_output=True);print('deletions',k,r.stdout.strip(),flush=True)
