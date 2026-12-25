"""Exact three-special-symbol insertion into a fixed eight-symbol projection.
Enumerate 4^8 ordered base-set partitions vectorized; add only violated
interval cuts (with all relabelings of special symbols). No permutation
enumeration and no assertion of nonexistence on a solver cap.
"""
import sys,time,itertools,collections
from pathlib import Path
import numpy as np
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from two_insert import all_dp
from single_insert import dp
from interval_subsumption import minimal

def solve(seq,special,target,budget=50000,roundcap=100):
 st=time.monotonic();alphabet=sorted(set(seq)-set(special));base=[x for x in seq if x in alphabet];L=len(base);M=(1<<len(alphabet))-1;Q=7;slots=Q*(L+1)
 D=all_dp(base,alphabet);R=dp(base[::-1],alphabet)
 if D[0,M]>L:return False,None,'base impossible'
 # Lists of base alphabet ordered partitions S,T,U,V.
 A=[]
 for S in range(M+1):
  rest=M^S;T=rest
  while True:
   rest2=rest^T;U=rest2
   while True:
    V=rest2^U;f=int(D[0,S]);g=L-R[V]
    if f>g:return False,None,'base projection impossible'
    A.append((Q*f,Q*g+Q-1,T,U))
    if U==0:break
    U=(U-1)&rest2
   if T==0:break
   T=(T-1)&rest
 arr=np.array(A,dtype=np.int32);lo,hi,T,U=arr.T
 def intmask(a,b):
  a=max(0,int(a));b=min(slots-1,int(b));return ((1<<(b-a+1))-1)<<a if a<=b else 0
 P=IDPool();X=np.array([[P.id(('special',p,c))for c in range(3)]for p in range(slots)],dtype=np.int32);O=[P.id(('occup',p))for p in range(slots)];F=CNF()
 for p in range(slots):
  r=list(map(int,X[p]));F.append([-O[p]]+r)
  for x in r:F.append([-x,O[p]])
  for a,b in itertools.combinations(r,2):F.append([-a,-b])
  # pack slots, forbid adjacent repeats within a gap
  if p%Q:
   F.append([-O[p],O[p-1]])
   for c in range(3):F.append([-int(X[p,c]),-int(X[p-1,c])])
 K=target-L
 if K<0:return False,None,'base too long'
 F.extend(CardEnc.atmost(O,bound=K,vpool=P,encoding=EncType.seqcounter))
 # Every all-three-in-one-region partition needs at least 7 special
 # occurrences in that region (the known exact 3-symbol supersequence).
 W=set((Q*int(D[0,S]),Q*(L-R[M^S])+Q-1)for S in range(M+1))
 small=[]
 for a,b in sorted(W,key=lambda p:p[1]-p[0]):
  if not any(a<=c and d<=b for c,d in small):small.append((a,b))
 for a,b in small:
  if b-a+1<7:return False,None,'window too short'
  F.extend(CardEnc.atleast(O[a:b+1],bound=7,vpool=P,encoding=EncType.seqcounter))
  for c in range(3):F.append(list(map(int,X[a:b+1,c])))
 print('special',special,'base',L,'budget',K,'partitions',len(A),'windows',len(small),'vars',F.nv,'clauses',len(F.clauses),flush=True)
 G=[[]for _ in range(L+1)];g=0
 for x in seq:
  if x in special:G[g].append(special.index(x))
  else:g+=1
 phase=set()
 for g,row in enumerate(G):
  for i,c in enumerate(row[:Q]):phase.add(int(X[Q*g+i,c]));phase.add(O[Q*g+i])
 phases=[int(x)if int(x)in phase else -int(x)for x in X.flat]+[x if x in phase else -x for x in O]
 perms=list(itertools.permutations(range(3)));learned=set();nround=0
 def faults(model):
  N=np.full((slots+1,3),slots,dtype=np.int32)
  for p in range(slots-1,-1,-1):
   N[p]=N[p+1]
   for c in range(3):
    if int(X[p,c])in model:N[p,c]=p
  raw=set();totalbad=0
  for a,b,c in perms:
   p=N[lo,a];badp=p>hi
   # N indexing includes sentinel; D for missing p uses L as clamp,
   # then overridden by the earlier failure mask.
   bp=np.where(T==0,p+1,Q*D[np.minimum(p//Q,L),T]);bp=np.minimum(bp,slots)
   q=N[bp,b];badq=(q>hi)&~badp
   cp=np.where(U==0,q+1,Q*D[np.minimum(q//Q,L),U]);cp=np.minimum(cp,slots)
   r=N[cp,c];badr=(r>hi)&~badp&~badq
   totalbad+=int(np.count_nonzero(badp|badq|badr))
   # canonical masks: special labels interchangeable, add all 6 permutations
   # of the same list of 1-3 intervals, regardless of failing orientation.
   for row in np.unique(np.stack((lo[badp],hi[badp]),axis=1),axis=0):
    v=intmask(*row)
    for i in range(3):raw.add(v<<(i*slots))
   for row in np.unique(np.stack((lo[badq],p[badq]-1,bp[badq],hi[badq]),axis=1),axis=0):
    v,w=intmask(*row[:2]),intmask(*row[2:])
    for i,j,k in perms:raw.add((v<<(i*slots))|(w<<(j*slots)))
   for row in np.unique(np.stack((lo[badr],p[badr]-1,bp[badr],q[badr]-1,cp[badr],hi[badr]),axis=1),axis=0):
    v,w,z=intmask(*row[:2]),intmask(*row[2:4]),intmask(*row[4:])
    for i,j,k in perms:raw.add((v<<(i*slots))|(w<<(j*slots))|(z<<(k*slots)))
  return totalbad,raw
 with Solver(name='cadical195',bootstrap_with=F)as s:
  s.set_phases(phases)
  for it in range(roundcap):
   s.conf_budget(budget);q=s.solve_limited()
   if q is not True:return q,None,('rounds',it,'learned',len(learned),'seconds',time.monotonic()-st)
   Z={v for v in s.get_model()if v>0};bad,raw=faults(Z)
   if bad==0:
    W=[]
    for g in range(L+1):
     for j in range(Q):
      for c,x in enumerate(special):
       if int(X[Q*g+j,c])in Z:W.append(x)
     if g<L:W.append(base[g])
    assert len(W)<=target and dp(W,sorted(set(seq)))[-1]<=len(W),W
    return True,W,('rounds',it,'learned',len(learned),'seconds',time.monotonic()-st)
   # Subsumption across this batch only; previously learned clauses
   # already constrain the current assignment, hence at least one new cut.
   raw-=learned
   ms=minimal(raw,slots,3);assert ms
   for z in ms:
    learned.add(z);cl=[]
    while z:
     v=(z&-z).bit_length()-1;z^=1<<v;cl.append(int(X[v%slots,v//slots]))
    s.add_clause(cl)
   if it%5==0:print('round',it,'bad partitions/orders',bad,'raw cuts',len(raw),'minimal',len(ms),'total',len(learned),'sec',time.monotonic()-st,flush=True)
 return None,None,('round cap',roundcap,'learned',len(learned),'seconds',time.monotonic()-st)
if __name__=='__main__':
 src=sys.argv[1];target=int(sys.argv[2]);sp=list(map(int,sys.argv[3:6]));budget=int(sys.argv[6])if len(sys.argv)>6 else 50000
 w=list(map(int,Path(src).read_text().split()));r,W,I=solve(w,sp,target,budget)
 print('RESULT',src,sp,target,r,I,flush=True)
 if W:
  out='triple-'+Path(src).stem+'-'+''.join(chr(x+64)for x in sp)+'-'+str(len(W))+'.txt';Path(out).write_text(' '.join(map(str,W))+'\n');print(out)
  if len(W)<=100:Path('answer-triple.txt').write_text(' '.join(map(str,W))+'\n')
