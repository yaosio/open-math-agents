"""Exact two-bit lifting of forced unique triple projections of a near-basis."""
from itertools import combinations
from collections import Counter,defaultdict
from pathlib import Path
import json,time
A=[0]+json.loads(Path('agent-addopt-11-49code.json').read_text())
N=len(A)
r=[0]*1024
for a,b in combinations(A,2):r[a^b]+=1
holes=[i for i in range(1,1024) if not r[i]]
def spans():
 out={}
 for x,y,z in combinations(A,3):
  h1,h2=x^y,x^z
  if any(r[d]!=1 for d in [h1,h2,h1^h2]):continue
  H=tuple(sorted((0,h1,h2,h1^h2)))
  out.setdefault(H,(x,y,z))
 return out
def elim(eq,n):
 B={}
 for row,c in eq:
  while row:
   i=row.bit_length()-1
   if i not in B:B[i]=(row,c);break
   b,d=B[i];row^=b;c^=d
  else:
   if c:return None
 return B
def prepare(H,tr):
 x,y,z=tr; A0=[v^x for v in A]
 H=[0,x^y,x^z,y^z]
 # canonical quotient representative is linear (choose highest pivots in H, clear).
 def q(a):return min(a^h for h in H)
 ids=[i for i,a in enumerate(A0) if q(a)==0];assert len(ids)==3
 tag0={i:H.index(A0[i]) for i in ids}
 singleton=[i for i in range(N) if i not in ids]
 index={i:j for j,i in enumerate(singleton)};Q=[q(a) for a in A0]
 assert len(set(Q))==N-2
 E=defaultdict(list)
 for i,j in combinations(range(N),2):
  if Q[i]==Q[j]:continue
  row=0;c=0
  for p in i,j:
   if p in tag0:c^=tag0[p]
   else:row^=1<<index[p]
  E[Q[i]^Q[j]].append((row,c))
 assert len(E)==255 and min(map(len,E.values()))>=4
 eq=[];ne=[]
 for d,es in E.items():
  if len(es)==4:
   row=c=0
   for a,b in es:row^=a;c^=b
   eq.append((row,c))
   for (a,b),(c,d) in combinations(es,2):ne.append((a^c,b^d))
 # linear quotient gauge; choose independent singleton q to prescribe tags0.
 basis={}
 for i in singleton:
  v=Q[i]
  while v:
   k=v.bit_length()-1
   if k not in basis:basis[k]=v;eq.append((1<<index[i],0));break
   v^=basis[k]
 assert len(basis)==8
 return elim(eq,N-3),ne,E,(A0,Q,index,tag0,H)
def main():
 t=time.time();SP=spans();eligible=[(H,tr) for H,tr in SP.items() if all(sum(r[h^z] for z in H)>=4 for h in holes)]
 print('unique triangle spans',len(SP),'eligible by four-lift capacity',len(eligible),'sec',time.time()-t,flush=True)
 stats=Counter();cases=[]
 for H,tr in eligible:
  B,ne,E,dat=prepare(H,tr)
  if B is None:stats['xor contradiction']+=1;continue
  k=N-3-len(B);stats[f'free {k}']+=1;cases.append((H,tr,k))
 print(stats, 'sec',time.time()-t,flush=True)
 print('consistent cases',cases[:20],flush=True)
 Path('triangle-lift-eligible.json').write_text(json.dumps(cases))
if __name__=='__main__':main()
