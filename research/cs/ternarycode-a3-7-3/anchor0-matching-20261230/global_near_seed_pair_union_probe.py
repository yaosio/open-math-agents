"""Constructive recombination of newly distinct near sets via exact MIS
on their actual union. Solver-negative results are exploratory unless
independently replayed; positive witnesses are directly checked.
"""
from pathlib import Path
import itertools as I,sys,subprocess,json,time
F=[Path(x) for x in sys.argv[2:]];S=[set(map(int,p.read_text().split())) for p in F];W=list(I.product(range(3),repeat=7))
assert all(len(q)==100 for q in S)
def d(a,b):return sum(x!=y for x,y in zip(W[a],W[b]))
R=[];seen=set();start=time.monotonic()
for i,j in I.combinations(range(len(S)),2):
 if not('227' in str(F[i]) or '271' in str(F[i]) or '227' in str(F[j]) or '271' in str(F[j])):continue
 V=sorted(S[i]|S[j]);key=tuple(V)
 if key in seen:continue
 seen.add(key)
 z=subprocess.run(['/tmp/a373-union-mis-nt','1','100','1','1'],input=str(len(V))+' '+ ' '.join(map(str,V)),capture_output=True,text=True,timeout=5)
 a=z.stdout.strip();R.append(dict(i=i,j=j,pool=len(V),result=a))
 if a.startswith('ANSWER'):
  Q=list(map(int,a.splitlines()[0].split()[1:]));assert len(set(Q))==100 and all(d(a,b)>=3 for a,b in I.combinations(Q,2))
  Path('/tmp/a373-near-pair-union-ANSWER.txt').write_text('\n'.join(''.join(map(str,W[w])) for w in Q)+'\n');print('ACTUAL100 VERIFIED',i,j,flush=True);break
 if len(R)%20==0:print('done',len(R),'caps',sum(r['result'].startswith('CAP') for r in R),'sec',round(time.monotonic()-start,2),flush=True)
 if time.monotonic()-start>90:break
Path(sys.argv[1]).write_text(json.dumps(dict(files=[p.name for p in F],results=R)))
print('END',len(R),'cap',sum(r['result'].startswith('CAP') for r in R),flush=True)
