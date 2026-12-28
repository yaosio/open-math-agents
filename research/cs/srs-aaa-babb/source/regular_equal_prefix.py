"""Symbolic language of all expansions of 0+ with equal start/end residues.
Each step applies one rational transducer with fixed start=end residue.
If some resulting regular language contains a pure2 word (possibly empty
after all2 was consumed) we have a cyclic zero path. Canonical minimal DFA
merges equal languages, not just equal concrete words. No word length cap.
"""
import collections,itertools,time,sys
def minimize(T,F):
 n=len(T);p=[int(x) for x in F]
 while True:
  d={};q=[d.setdefault((p[i],*(p[j] for j in T[i])),len(d)) for i in range(n)]
  if len(set(q))==len(set(p)):p=q;break
  p=q
 nt=[None]*len(set(p));nf=[None]*len(nt)
 for i in range(n):nt[p[i]]=tuple(p[j] for j in T[i]);nf[p[i]]=F[i]
 # canonical BFS from initial
 O=[p[0]];D={p[0]:0};A=[];B=[]
 for i in O:
  row=[]
  for j in nt[i]:
   if j not in D:D[j]=len(O);O.append(j)
   row.append(D[j])
  A.append(tuple(row));B.append(bool(nf[i]))
 return tuple(A),tuple(B)
def contains_pure2(D):
 T,F=D;p=0;v=set()
 while p not in v:
  if F[p]:return True
  v.add(p);p=T[p][2]
 return False
def image(D,z0,z1,cap=20000):
 T,F=D;n=len(T);E=[[set() for _ in range(4)] for _ in range(3*n)]
 def new():E.append([set() for _ in range(4)]);return len(E)-1
 for q in range(n):
  for z in range(3):
   i=3*q+z
   E[i][3].add(3*T[q][2]+(z+1)%3)
   for b in [0,1]:
    j=3*T[q][b];a=(b-z)%3
    # share padding automaton by destination and b and residue? here distinct.
    v=new();E[i][3].add(v)
    for _ in range(a):w=new();E[v][0].add(w);v=w
    w=new();x=new();E[v][0].add(w);E[w][0].add(x);E[x][0].add(v)
    E[v][b+1].add(j)
 final={3*q+z1 for q,x in enumerate(F) if x}
 @__import__('functools').lru_cache(None)
 def closure(i):
  S={i};Q=[i]
  for a in Q:
   for b in E[a][3]:
    if b not in S:S.add(b);Q.append(b)
  return frozenset(S)
 def cl(S):return frozenset().union(*(closure(i) for i in S))
 start=cl({z0});O=[start];M={start:0};A=[];B=[]
 for S in O:
  B.append(bool(final&S));row=[]
  for c in range(3):
   R=cl(set().union(*(E[i][c] for i in S)))
   if R not in M:M[R]=len(O);O.append(R)
   row.append(M[R])
  A.append(tuple(row))
  if len(O)>cap:raise MemoryError
 if not any(B):return None
 return minimize(A,B)
def main(maxd):
 # 0+; one accepting state after 0, one dead state for nonzero.
 D=(((1,2,2),(1,2,2),(2,2,2)),(False,True,False))
 L={D:''};seen={D};t=time.monotonic()
 for i in range(1,maxd+1):
  Q={};tt=time.monotonic()
  for D,w in L.items():
   for z in range(3):
    try:E=image(D,z,z)
    except MemoryError:print('STOP determinization cap',i,w,z,flush=True);return
    if E is None:continue
    if contains_pure2(E):
     print('TERMINAL PATH',i,w+str(z),'states',len(E[0]),flush=True);return
    Q[E]=w+str(z)
  print('depth',i,'languages',len(Q),'total states',sum(len(d[0]) for d in Q),'max states',max([len(d[0]) for d in Q],default=0),'time',time.monotonic()-tt,flush=True)
  if not Q:print('PROVED empty images',i,flush=True);return
  if all(d in seen for d in Q):print('PROVED regular language recurrence',i,flush=True);return
  L={d:w for d,w in Q.items() if d not in seen};seen.update(Q)
  if len(L)>1000 or time.monotonic()-t>90:print('STOP growth',flush=True);return
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 20)
