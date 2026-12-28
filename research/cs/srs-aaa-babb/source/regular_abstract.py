"""Overapproximate equal-residue regular images by merging states according
to bounded residual-language observations. If the resulting finite set of
abstract languages closes and avoids pure2, it is a global certificate.
A pure2 in an abstraction is only spurious/unknown, never a counterexample.
"""
import sys,time,collections
from regular_equal_prefix import image,minimize,contains_pure2
def abstract(D,k):
 T,F=D;n=len(T);p=[int(x) for x in F]
 for _ in range(k):
  d={};q=[d.setdefault((p[i],*(p[j] for j in T[i])),len(d)) for i in range(n)]
  if len(set(q))==len(set(p)):return D
  p=q
 m=len(set(p));E=[[set() for _ in range(3)] for _ in range(m)];A=[False]*m
 for i in range(n):
  A[p[i]]|=F[i]
  for c in range(3):E[p[i]][c].add(p[T[i][c]])
 U=[frozenset([p[0]])];Dct={U[0]:0};Rows=[];Fs=[]
 for S in U:
  Fs.append(any(A[x] for x in S));row=[]
  for c in range(3):
   R=frozenset().union(*(E[i][c] for i in S))
   if R not in Dct:Dct[R]=len(U);U.append(R)
   row.append(Dct[R])
  Rows.append(tuple(row))
  if len(U)>20000:raise MemoryError
 return minimize(Rows,Fs)
def main(k,maxd):
 D=(((1,2,2),(1,2,2),(2,2,2)),(False,True,False));L={D:''};seen={D};t=time.monotonic()
 for i in range(1,maxd+1):
  Q={};tt=time.monotonic()
  for D,w in L.items():
   for z in range(3):
    try:
     E=image(D,z,z)
     if E is not None:E=abstract(E,k)
    except MemoryError:print('STOP determinization cap',i,w,z,flush=True);return
    if E is None:continue
    if contains_pure2(E):print('SPURIOUS OR POSSIBLE TERMINAL',i,w+str(z),'states',len(E[0]),flush=True);return
    Q[E]=w+str(z)
  print('depth',i,'languages',len(Q),'total states',sum(len(d[0]) for d in Q),'max states',max([len(d[0]) for d in Q],default=0),'time',time.monotonic()-tt,flush=True)
  if not Q or all(d in seen for d in Q):print('PROVED abstract recurrence',i,flush=True);return
  L={d:w for d,w in Q.items() if d not in seen};seen.update(Q)
  if len(L)>1000 or time.monotonic()-t>60:print('STOP growth',flush=True);return
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 20)
