from sign_global_rows import build,write
from itertools import combinations
from pathlib import Path
import sys,time
A=tuple(sorted((int(p)//2,int(e)//2)for p,e in(l.split()for l in Path(sys.argv[1]).read_text().splitlines())))
S={A};n=7
for a,b in combinations(range(len(A)),2):
 i,j=A[a];k,l=A[b]
 if i==k or j==l or i==l or k==j:continue
 z=list(A);z[a]=(i,l);z[b]=(k,j);S.add(tuple(sorted(z)))
T=sorted(S);idx=T.index(A);T[0],T[idx]=T[idx],T[0]
t=time.monotonic();counts=[]
for i,a in enumerate(T):
 order,rows,trans,c=build(a,n);counts.append((c[0][0],i,a))
 print(i,c[0][0],max(map(len,c)),flush=True)
print('TOTAL',sum(x[0]for x in counts),'seconds',time.monotonic()-t,flush=True)
for c,i,a in sorted(counts)[:10]:print('SMALL',i,c,flush=True)
for i in map(int,sys.argv[2:]):write(T[i],n,f'paper-global-row-topology-{i:03}.txt')
