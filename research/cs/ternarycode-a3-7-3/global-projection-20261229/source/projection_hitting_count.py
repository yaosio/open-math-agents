from projected_ball_prune import *
from pathlib import Path
import json,subprocess,sys
i=int(sys.argv[1]);P=json.load(open('/tmp/a373-projection-union-align.json'))[i]['union'];U=set(P);D={x:j for j,x in enumerate(P)}
C=[]
for c in range(243):
 z=B[c]&U;d=len(z)-9
 if d>0:assert d==1;C.append(z)
 if c in U:
  z=N[c]&U;d=len(z)-4
  if d>0:assert d==1;C.append(z|{c})
cores=[set(r['core']) for r in json.load(open(f'/tmp/a373-proj-union-{i}-benders-manifest.json'))]
for k in [0,5,10,20,len(cores)]:
 if k>len(cores):continue
 Q=[sorted(D[v] for v in z) for z in C+cores[:k]];data=f'{len(P)} {len(P)-100} {len(Q)} 50000000\n'+'\n'.join(' '.join(map(str,[len(q)]+q)) for q in Q)+'\n'
 r=subprocess.run(['/tmp/a373-hitting-count'],input=data,text=True,capture_output=True);print('cores',k,r.stdout.strip(),flush=True)
