# Independent exact replay of 18+1-block LP duals.
from pathlib import Path
import numpy as np,sys,json,time
from itertools import combinations
G=Path(sys.argv[1]).read_bytes().splitlines();R={int(l.split()[0]):list(map(int,l.split()[1:]))for l in Path(sys.argv[2]).read_text().splitlines()};C=json.loads(Path(sys.argv[3]).read_text());O=set(json.loads(Path(sys.argv[4]).read_text()));S=set(json.loads(Path(sys.argv[5]).read_text()))
assert len(C)+len(O)==len(S) and {x[0]for x in C}|O==S and not ({x[0]for x in C}&O)
start=time.time();struct=0;minmargin=None;pairs=list(combinations(range(21),2));n=len(pairs)
for idx,entries,margin in C:
 if idx not in R:assert not entries and margin==1;struct+=1;continue
 g=G[idx];adj=[set()for _ in range(21)];k=0
 for j in range(1,21):
  for i in range(j):
   if (g[1+k//6]-63)>>(5-k%6)&1:adj[i].add(j);adj[j].add(i)
   k+=1
 row=R[idx];m,h=row[:2];W=np.array(row[2:2+m],dtype=np.int64);T=np.array(row[2+m:]).reshape(h,4);X=np.zeros(m,dtype=np.int64);Y=np.zeros(h,dtype=np.int64);rhs=0;total=0
 for a,c in entries:
  assert 0<=a<=2*n and type(c)==int and c>=0;total+=c;assert total<10**15
  if a==2*n:X+=c*np.array([110-int(w).bit_count()*(21-int(w).bit_count())for w in W]);Y+=c*T[:,3];rhs+=2*c;continue
  i,j=pairs[a%n];lo=16 if j in adj[i] else 10;hi=lo if j in adj[i] or adj[i]&adj[j] else 14
  x=((W>>i)^(W>>j))&1;y=(((T[:,:3]>>i)^(T[:,:3]>>j))&1).sum(axis=1)
  if a<n:X+=c*x;Y+=c*y;rhs+=c*hi
  else:X-=c*x;Y-=c*y;rhs-=c*lo
 assert 18*int(X.min())+int(Y.min())-rhs==margin>0
 minmargin=margin if minmargin is None else min(minmargin,margin)
print('VERIFIED',len(C),'structural',struct,'open',len(O),'minMargin',minmargin,'seconds',time.time()-start)
