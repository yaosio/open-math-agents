from itertools import permutations
from agent_binary_quotient import build
from agent_uniform_contact import direct
import json,sys,subprocess,time
def family(k):
 C={}
 for p in permutations(range(3,k-1)):
  S=[1,k-1,*p,k-1,k-1,1,2];T=S+[0,0]
  l=[((T[i+1]-T[i])%k)*k+(T[i+2]-T[i+1])%k for i in range(len(S))]
  if len(set(l))==len(S)and 0 not in l:C.setdefault(sum(1<<x for x in l),(S,l))
 return list(C.values())
def test(k,cap):
 C=family(k);R,A,root,p=build(k);target=R.index((((1<<(k-1))-1)^2,2,0));anchor=next(i for i,(s,t,l,w)in enumerate(A)if s==root and l==0)
 inp=f'{k} {len(R)} {len(A)} {anchor} {target} {len(C)} {k+2}\n'+''.join(f'{s} {t} {l} {w}\n'for s,t,l,w in A)+''.join(' '.join(map(str,l))+'\n'for S,l in C)
 for mode,seed in ((1,0),(2,0),(1,11),(2,11)):
  raw=subprocess.check_output(['/tmp/suffix_family_heuristic',str(cap),str(seed),str(mode)],input=inp,text=True);line,ans=raw.splitlines();print(k,len(C),mode,seed,line,flush=True)
  if line.startswith('FOUND'):
   idx=int(line.split()[-1]);S,l=C[idx];W=[];phase=p
   for i in map(int,ans.split()):s,t,l,w=A[i];W.append((R[s][1]-phase)%k);phase=(phase+w)%k
   assert phase==1 and len(W)==k*k-k-2;W+=S;r=direct(W,k,3);assert 'S'in r
   print('EXACT',k,'suffix',S,'contact',r['uniform contact'],flush=True);json.dump({'k':k,'n':3,'W':W,'suffix':S,'d':r['d'],'S':r['S']},open(f'suffix-family-heuristic-{k}-witness.json','w'));return
  if line.startswith('UNSAT'):return

for k in map(int,sys.argv[1:]or [11]):test(k,5000000)
