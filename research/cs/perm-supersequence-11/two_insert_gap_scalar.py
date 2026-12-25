"""Exact gap-level two-letter insertion, removing slot ordering symmetry.
Five vars per gap: A,B,AB,BA,extra. Only A,B,extra cost symbols.
Nonempty middle sets give two-track interval cuts; empty middle groups
give interval-or-order cuts. See two_insert.py for independent slot model.
"""
from pathlib import Path
import sys,time,itertools
import numpy as np
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from single_insert import dp
from two_insert import all_dp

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
 span=L+1
 def interval(a,b):
  a=max(a,0);b=min(b,L);return ((1<<(b-a+1))-1)<<a if a<=b else 0
 raw=set()
 def add(A,B,AB=0):
  raw.add(A|(B<<span)|(AB<<(2*span)));raw.add(B|(A<<span)|(AB<<(3*span)))
 for f,g in set(Q)|empty:
  add(interval(f,g),0)
  V=Q.get((f,g))
  if V is not None:
   for p in range(f,g+1):add(interval(f,p-1),interval(int(V[p]),g))
  if (f,g)in empty:
   O=interval(f,g)
   for p in range(f,g+1):add(interval(f,p-1),interval(p+1,g),O)
 if 0 in raw:return None,None
 minimal=[]
 for c in sorted(raw,key=lambda x:(x.bit_count(),x)):
  if not any(c&w==w for w in minimal):minimal.append(c)
 return minimal,(len(Q),len(empty),len(raw),len(minimal))

def solve(seq,a,b,target,budget=100000,solver='cadical195',use_relax=False):
 st=time.monotonic();alphabet=sorted(set(seq)-{a,b});base=[x for x in seq if x not in(a,b)];L=len(base);span=L+1
 C,info=cuts(base,alphabet)
 if C is None:return False,None,'projection impossible'
 P=IDPool();X=[[P.id((i,c))for c in range(5)]for i in range(span)];F=CNF()
 for A,B,AB,BA,E in X:
  F.extend([[-AB,A],[-AB,B],[-BA,A],[-BA,B],[-A,-B,AB,BA],[-AB,-BA,E],[-E,AB],[-E,BA]])
 for mask in C:
  z=mask;cl=[]
  while z:
   i=(z&-z).bit_length()-1;z^=1<<i;cl.append(X[i%span][i//span])
  F.append(cl)
 k=target-L
 if k<0:return False,None,'base already too long'
 F.extend(CardEnc.atmost([r[c]for r in X for c in (0,1,4)],bound=k,vpool=P,encoding=EncType.seqcounter))
 present=set();g=0;G=[[]for _ in range(span)]
 for v in seq:
  if v in(a,b):G[g].append(v)
  else:g+=1
 for i,row in enumerate(G):
  ab=any(x==a and b in row[j+1:]for j,x in enumerate(row));ba=any(x==b and a in row[j+1:]for j,x in enumerate(row))
  for c,ok in enumerate((a in row,b in row,ab,ba,ab and ba)):
   if ok:present.add(X[i][c])
 with Solver(name=solver,bootstrap_with=F)as s:
  s.set_phases([v if v in present else -v for row in X for v in row]);s.conf_budget(budget);r=s.solve_limited()
  if r is True:
   M={v for v in s.get_model()if v>0};W=[]
   for p,(A,B,AB,BA,E) in enumerate(X):
    if AB in M and BA in M:W.extend([a,b,a])
    elif AB in M:W.extend([a,b])
    elif BA in M:W.extend([b,a])
    elif A in M:W.append(a)
    elif B in M:W.append(b)
    if p<L:W.append(base[p])
   assert len(W)<=target and dp(W,sorted(set(seq)))[-1]<=len(W),W
   return True,W,(info,F.nv,len(F.clauses),time.monotonic()-st)
 return r,None,(info,F.nv,len(F.clauses),time.monotonic()-st)
if __name__=='__main__':
 src=sys.argv[1];target=int(sys.argv[2]);a=int(sys.argv[3]);b=int(sys.argv[4]);budget=int(sys.argv[5])if len(sys.argv)>5 else 100000
 seq=list(map(int,Path(src).read_text().split()));r,W,info=solve(seq,a,b,target,budget)
 print(src,a,b,'target',target,'RESULT',r,'statistics',info,flush=True)
 if W:
  out=f'gap-{Path(src).stem}-{a}-{b}-{len(W)}.txt';Path(out).write_text(' '.join(map(str,W))+'\n');print(out,flush=True)
  if len(W)<=100 and len(set(W))==11:Path('answer-two-gap.txt').write_text(' '.join(map(str,W))+'\n')
