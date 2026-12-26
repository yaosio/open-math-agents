from itertools import permutations
from agent_binary_quotient import build
from agent_uniform_contact import direct
import json,sys,subprocess,time
def family(k,b):
 C={}
 for p in permutations(x for x in range(1,k-1)if x not in (b-1,b)):
  S=[b-1,k-1,*p,k-1,k-1,b-1,b];T=S+[0,0]
  l=[((T[i+1]-T[i])%k)*k+(T[i+2]-T[i+1])%k for i in range(len(S))]
  if len(set(l))==len(S)and 0 not in l:C.setdefault(sum(1<<x for x in l),(S,l))
 return list(C.values())
def test(k,b,cap,R,A,root,p):
 C=family(k,b);target=R.index((((1<<(k-1))-1)^(1<<(b-1)),b,0));anchor=next(i for i,(s,t,l,w)in enumerate(A)if s==root and l==0)
 if not C:return False
 inp=f'{k} {len(R)} {len(A)} {anchor} {target} {len(C)} {k+2}\n'+''.join(f'{s} {t} {l} {w}\n'for s,t,l,w in A)+''.join(' '.join(map(str,l))+'\n'for S,l in C)
 for seed in (0,):
  raw=subprocess.check_output(['/tmp/suffix_family_search',str(cap),str(seed)],input=inp,text=True);line,ans=raw.splitlines();print(k,b,len(C),seed,line,flush=True)
  if line.startswith('FOUND'):
   idx=int(line.split()[-1]);S,l=C[idx];W=[];phase=p
   for i in map(int,ans.split()):s,t,l,w=A[i];W.append((R[s][1]-phase)%k);phase=(phase+w)%k
   assert phase==1 and len(W)==k*k-k-2;W+=S;r=direct(W,k,3);assert 'S'in r
   print('EXACT',k,'suffix',S,'contact',r['uniform contact'],flush=True);json.dump({'k':k,'n':3,'W':W,'suffix':S,'d':r['d'],'S':r['S']},open(f'suffix-family-b{b}-{k}-witness.json','w'));return True
  if line.startswith('UNSAT'):return False
 return False

k=int(sys.argv[1])if len(sys.argv)>1 else 11
R,A,root,p=build(k)
for b in range(3,k-1):
 if test(k,b,2000000,R,A,root,p):break
