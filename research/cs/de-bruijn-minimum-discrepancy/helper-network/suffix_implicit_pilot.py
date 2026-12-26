from itertools import permutations
from agent_uniform_contact import direct
import subprocess,json,sys,time
def family(k,b):
 C={}
 for p in permutations(x for x in range(1,k-1)if x not in (b-1,b)):
  S=[b-1,k-1,*p,k-1,k-1,b-1,b];T=S+[0,0]
  l=[((T[i+1]-T[i])%k)*k+(T[i+2]-T[i+1])%k for i in range(len(S))]
  if len(set(l))==len(S)and 0 not in l:C.setdefault(sum(1<<x for x in l),(S,l))
 return list(C.values())
for k,b in [(6,2),(9,2),(10,2),(11,3),(12,3)]:
 t=time.monotonic();C=family(k,b);inp=f'{k} {b} {len(C)} {k+2}\n'+''.join(' '.join(map(str,l))+'\n'for S,l in C)
 print('build suffixes only',k,b,len(C),round(time.monotonic()-t,4),flush=True)
 cap=2000000 if k<=11 else 1000000
 raw=subprocess.check_output(['/tmp/suffix_implicit',str(cap)],input=inp,text=True);line,ans=raw.splitlines();print(k,b,line,flush=True)
 if line.startswith('FOUND'):
  S,l=C[int(line.split()[-1])];labels=list(map(int,ans.split()))+l;assert len(labels)==k*k and len(set(labels))==k*k
  W=[];x=0
  for l in labels:W.append(x);x=(x+l//k)%k
  assert x==0 and W[-len(S):]==S and all((W[(i+2)%len(W)]-W[(i+1)%len(W)])%k==l%k for i,l in enumerate(labels))
  r=direct(W,k,3);assert 'S'in r
  print('independently exact',k,len(r['S']),flush=True)
  json.dump({'k':k,'n':3,'W':W,'suffix':S,'d':r['d'],'S':r['S']},open(f'suffix-implicit-{k}-witness.json','w'))
