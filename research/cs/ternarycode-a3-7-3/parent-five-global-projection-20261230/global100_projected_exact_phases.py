"""Normalize plausible near100 parent-extension candidates into the
WLOG adjacent prefix 00000,10000 / hidden00,11. Actual word-label
phases only; no restriction on SAT solution. Diverse parent choices.
"""
import sys,json,itertools as I
J=json.load(open(sys.argv[1]));M=json.load(open(sys.argv[2]));P=J['parents'];T=J['projections'];F=list(I.product(range(3),repeat=5));ix={w:i for i,w in enumerate(F)};W=list(I.product(range(3),repeat=7))
A=[]
for line in open(sys.argv[3]):
 p,t,x=map(int,line.split());visible=T[t];hidden=[j for j in range(7) if j not in visible];Z=[tuple(W[w][j] for j in visible) for w in P[p]];L=[tuple(W[w][j] for j in hidden) for w in P[p]]
 # Choose omitted symbols minimizing pair violations against valid99.
 X=F[x];h=min(I.product(range(3),repeat=2),key=lambda h:sum(sum(a!=b for a,b in zip(X,z))+sum(a!=b for a,b in zip(h,l))<3 for z,l in zip(Z,L)))
 bad=sum(sum(a!=b for a,b in zip(X,z))+sum(a!=b for a,b in zip(h,l))<3 for z,l in zip(Z,L))
 edge=next(((i,j) for i,j in I.combinations(range(99),2) if sum(a!=b for a,b in zip(Z[i],Z[j]))==1),None)
 if edge is None:continue
 i,j=edge;axis=next(k for k in range(5) if Z[i][k]!=Z[j][k]);perm=[axis]+[k for k in range(5) if k!=axis];root=Z[i];scale=(Z[j][axis]-root[axis])%3
 norm=lambda z:tuple((z[k]-root[k])*(scale if k==axis else 1)%3 for k in perm)
 hm=[]
 for k in range(2):
  a,b=L[i][k],L[j][k];assert a!=b;hm.append({a:0,b:1,3-a-b:2})
 phase={}
 for z,l in zip(Z+[X],L+[h]):
  w=ix[norm(z)];assert w not in phase;phase[w]=tuple(hm[k][l[k]] for k in range(2))
 assert phase[0]==(0,0) and phase[81]==(1,1)
 A.append((bad,p,t,x,phase))
A.sort(key=lambda z:z[:4]);out=[];seen=set()
for bad,p,t,x,Q in A:
 if p in seen:continue
 seen.add(p);V=[]
 for i,row in enumerate(M['Y']):
  V.append(M['X'][i] if i in Q else -M['X'][i])
  for c in range(2):
   for a,v in enumerate(row[c]):V.append(v if i in Q and Q[i][c]==a else -v)
 out.append((bad,p,t,x,V))
 if len(out)>=int(sys.argv[4]):break
for bad,p,t,x,V in out:print('seed',bad,p,t,x,file=sys.stderr);print(len(V),*V)
