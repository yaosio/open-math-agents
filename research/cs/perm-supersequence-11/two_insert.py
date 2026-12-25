"""Exact two-symbol insertion for a fixed base word.
Three slots per gap suffice: within any gap both special symbols occur at
most once in a requested permutation, so ABA/BAB preserves all possibilities.
For every ordered partition S,T,U of base symbols, greedily match S,
first special, T, second special, U. Use worst prefix/middle and suffix.
Monotonicity yields necessary and sufficient interval-OR cut clauses;
identical bounds aggregated and clauses subsumed before SAT.
"""
from pathlib import Path
import sys,time,itertools,collections
import numpy as np
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from single_insert import dp

def all_dp(seq,alphabet):
 n=len(alphabet);L=len(seq);idx={v:i for i,v in enumerate(alphabet)};M=1<<n
 nxt=np.full((L+2,n),L+1,dtype=np.int16)
 for p in range(L-1,-1,-1):
  nxt[p]=nxt[p+1];nxt[p,idx[seq[p]]]=p+1
 f=np.zeros((L+1,M),dtype=np.int16);f[:,0]=np.arange(L+1)
 for S in range(1,M):
  q=S;z=f[:,S]
  while q:
   j=(q&-q).bit_length()-1;q^=1<<j
   np.maximum(z,nxt[f[:,S^(1<<j)],j],out=z)
 return f

def cuts(base,alphabet):
 n=len(alphabet);L=len(base);M=(1<<n)-1;D=all_dp(base,alphabet)
 if D[0,M]>L:return None,None
 R=dp(base[::-1],alphabet);Q={};empty=set()
 for S in range(M+1):
  f=int(D[0,S]);rest=M^S;T=rest
  while True:
   U=rest^T;g=L-R[U]
   if f>g:return None,None
   k=(f,g)
   if T:
    V=D[:,T]
    if k not in Q:Q[k]=V.copy()
    else:np.maximum(Q[k],V,out=Q[k])
   else:empty.add(k)
   if T==0:break
   T=(T-1)&rest
 slots=3*(L+1)
 def interval(a,b):
  a=max(a,0);b=min(b,slots-1)
  return ((1<<(b-a+1))-1)<<a if a<=b else 0
 raw=set()
 def add(A,B):
  raw.add(A|(B<<slots));raw.add(B|(A<<slots))
 for f,g in set(Q)|empty:
  a=3*f;last=3*g+2
  add(interval(a,last),0)
  V=Q.get((f,g))
  if V is not None:
   # For T nonempty, all three slots have same lower B gap;
   # the first cut in each gap is strongest.
   for p in range(f,g+1):
    b=3*int(V[p]);add(interval(a,3*p-1),interval(b,last))
  if (f,g)in empty:
   for t in range(a,last+1):add(interval(a,t-1),interval(t+1,last))
 if 0 in raw:return None,None
 minimal=[]
 for c in sorted(raw,key=lambda x:(x.bit_count(),x)):
  if not any(c&w==w for w in minimal):minimal.append(c)
 info=(len(Q),len(empty),len(raw),len(minimal))
 return minimal,info

def solve(seq,a,b,target,budget=100000,solver='cadical195',save=True):
 st=time.monotonic();alphabet=sorted(set(seq)-{a,b});base=[x for x in seq if x not in(a,b)];L=len(base);n=len(alphabet);slots=3*(L+1)
 C,info=cuts(base,alphabet)
 if C is None:return False, None, 'projection impossible'
 P=IDPool();X=[[P.id((i,c))for c in range(2)]for i in range(slots)];F=CNF()
 for i in range(slots):F.append([-X[i][0],-X[i][1]])
 # No empty gaps inside occupied 3-slot block, and alternating letters.
 for p in range(L+1):
  for j in (1,2):
   i=3*p+j
   for c in (0,1):
    F.append([-X[i][c],X[i-1][1-c]])
 for mask in C:
  z=mask;cl=[]
  while z:
   i=(z&-z).bit_length()-1;z^=1<<i;cl.append(X[i%slots][i//slots])
  F.append(cl)
 k=target-L
 if k<0:return False,None,'base already too long'
 F.extend(CardEnc.atmost([x for r in X for x in r],bound=k,vpool=P,encoding=EncType.seqcounter))
 phases=[];p=0;j=0;present=set()
 for v in seq:
  if v in(a,b):
   if j<3:present.add(X[3*p+j][int(v==b)])
   j+=1
  else:p+=1;j=0
 phases=[v if v in present else -v for r in X for v in r]
 with Solver(name=solver,bootstrap_with=F)as s:
  s.set_phases(phases);s.conf_budget(budget);r=s.solve_limited()
  if r is True:
   M={v for v in s.get_model()if v>0};W=[]
   for p in range(L+1):
    for j in range(3):
     for c,v in enumerate((a,b)):
      if X[3*p+j][c]in M:W.append(v)
    if p<L:W.append(base[p])
   assert len(W)<=target and dp(W,sorted(set(seq)))[-1]<=len(W),W
   return True,W,(info,F.nv,len(F.clauses),time.monotonic()-st)
 return r,None,(info,F.nv,len(F.clauses),time.monotonic()-st)
if __name__=='__main__':
 src=sys.argv[1];target=int(sys.argv[2]);a=int(sys.argv[3]);b=int(sys.argv[4]);budget=int(sys.argv[5])if len(sys.argv)>5 else 150000
 seq=list(map(int,Path(src).read_text().split()));r,W,info=solve(seq,a,b,target,budget)
 print(src,a,b,'target',target,'RESULT',r,'statistics',info,flush=True)
 if W:
  out=f'two-{Path(src).stem}-{a}-{b}-{len(W)}.txt';Path(out).write_text(' '.join(map(str,W))+'\n');print(out,flush=True)
  if len(W)<=100 and len(set(W))==11:Path('answer-two-insert.txt').write_text(' '.join(map(str,W))+'\n')
