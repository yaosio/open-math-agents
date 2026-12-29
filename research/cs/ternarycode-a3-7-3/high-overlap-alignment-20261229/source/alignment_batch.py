"""Find high-overlap isometries for structurally similar but misaligned parents.
Selection of source pairs is heuristic; each completed threshold80 alignment
enumeration is exact. Outputs only independently verified codes."""
from pathlib import Path
import numpy as np,json,subprocess,time
from collections import Counter
P=[tuple(map(int,l.split())) for l in open('/tmp/a373-expanded-near-parents.txt').read().splitlines()[1:]]
F=np.array([[(i//3**(6-j))%3 for j in range(7)] for i in range(2187)],dtype=np.int8);D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
E=[];V=[]
for q in P:
 z=D[np.ix_(q,q)];E.append([int((z==j).sum()//2) for j in range(3,8)]);V.append(sorted((z==3).sum(1)))
E=np.array(E);V=np.array(V);M=np.zeros((len(P),2187),dtype=np.int16)
for i,q in enumerate(P):M[i,q]=1
O=M[:1087]@M[1087:].T;delta=np.abs(E[:1087,None,:]-E[None,1087:,:]).sum(2)
I,J=np.where((O<35)&(delta<=16));candidates=[]
for i,j in zip(I,J):
 j2=j+1087;v=int(np.abs(V[i]-V[j2]).sum())
 # Prioritize close total pair histogram and root-degree multiset.
 candidates.append((int(delta[i,j]),v,int(O[i,j]),int(i),int(j2)))
candidates.sort();chosen=[];count=Counter()
for r in candidates:
 i,j=r[-2:]
 if count[i]>=2 or count[j]>=2:continue
 chosen.append(r);count[i]+=1;count[j]+=1
 if len(chosen)==50:break
print('selected',len(chosen),flush=True)
Q=[];index={};pairs=set();records=[]
def add(q):
 q=tuple(sorted(q))
 if q not in index:index[q]=len(Q);Q.append(q)
 return index[q]
for k,(score,v,ov,i,j) in enumerate(chosen):
 f=Path(f'../scratch-cache/alignment-batch-{k}.txt')
 f.write_text(' '.join(map(str,P[i]))+'\n'+' '.join(map(str,P[j]))+'\n')
 o=f.with_suffix('.out')
 r=subprocess.run(['/tmp/a373-exact-high-overlap-alignment','80','0','10','10000',str(o)],input=f.read_text(),capture_output=True,text=True)
 assert r.returncode==0
 a=add(P[i]);B=[]
 for l in o.read_text().splitlines():
  q=tuple(map(int,l.split()));assert len(set(q))==99 and np.all(D[np.ix_(q,q)]+np.eye(99)*3>=3)
  overlap=len(set(q)&set(P[i]));assert 80<=overlap<99
  b=add(q)
  if a!=b:pairs.add(tuple(sorted((a,b))))
  B.append(overlap)
 records.append(dict(i=i,j=j,delta=score,root_distance=v,initial_overlap=ov,alignments=len(B),overlap=max(B) if B else None,log=r.stdout.strip()))
 print(k,i,j,'overlap',ov,'alignments',len(B),'max',max(B) if B else None,r.stdout.strip(),flush=True)
 Path('/tmp/a373-alignment-batch-results.json').write_text(json.dumps(records))
Path('/tmp/a373-alignment-batch-parents.txt').write_text(str(len(Q))+'\n'+'\n'.join(' '.join(map(str,q)) for q in Q)+'\n')
Path('/tmp/a373-alignment-batch-pairs.txt').write_text('\n'.join(f'{a} {b}' for a,b in sorted(pairs))+'\n')
print('parents',len(Q),'pairs',len(pairs),flush=True)
