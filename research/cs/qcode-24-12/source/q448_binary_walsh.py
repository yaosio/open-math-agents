#!/usr/bin/env python3
"""Q448 normalized case0 actual subset feasibility with sparse Walsh butterflies.
Only a scoped necessary-condition problem, not a full quantum code search."""
from q448_spectra import *
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
import time,sys
T,offs=cases[0];a=next(iter(spectra(T,True)));assert a==(4,4)+(12,)*12
V=IDPool();F=CNF();false=V.id();F.append([-false])
def var():return V.id()
def add(c):F.append(c)
def g_and(a,b):
 if a==false or b==false:return false
 if a==-false:return b
 if b==-false:return a
 v=var();add([-a,-b,v]);add([a,-v]);add([b,-v]);return v
def g_xor(a,b):
 if a==false:return b
 if b==false:return a
 if a==-false:return -b
 if b==-false:return -a
 v=var();F.extend([[a,b,-v],[-a,-b,-v],[a,-b,v],[-a,b,v]]);return v
def g_or(a,b):
 if a==false:return b
 if b==false:return a
 if a==-false or b==-false:return -false
 v=var();F.extend([[a,b,-v],[-a,v],[-b,v]]);return v
def addmod(A,B,carry=false):
 out=[]
 for x,y in zip(A,B):
  t=g_xor(x,y);out.append(g_xor(t,carry));carry=g_or(g_and(x,y),g_and(t,carry))
 return out
def addpos(A,B):
 k=max(len(A),len(B))+1
 return addmod(A+[false]*(k-len(A)),B+[false]*(k-len(B)))
def summ(bits):
 if not bits:return [false]
 if len(bits)==1:return bits
 k=len(bits)//2;return addpos(summ(bits[:k]),summ(bits[k:]))
def req(bits,n,sel=None):
 assert 0<=n<(1<<len(bits))
 for i,x in enumerate(bits):add(([-sel] if sel else [])+[x if n>>i&1 else -x])
def fwht(v):
 n=len(v);out=[list(x) for x in v]
 for d in range(n.bit_length()-1):
  st=1<<d
  for i in range(0,n,2*st):
   for j in range(st):
    x=out[i+j];y=out[i+j+st];x=x+[x[-1]];y=y+[y[-1]]
    out[i+j]=addmod(x,y);out[i+j+st]=addmod(x,[-a for a in y],-false)
 return out
C=[[var() for z in range(32)] for y in W]
for j in range(14):req(summ(C[j]),a[j])
# Ward constraints C+2T 8-divisible
from itertools import combinations
pts=[(((x|(y<<3))<<5)|z,C[j][z]) for j,(x,y) in enumerate(W) for z in range(32)]
eqs=set()
for k in (1,2,3):
 mod=1<<(4-k)
 for I in combinations(range(11),k):
  u=sum(1<<i for i in I);bits=tuple(v for p,v in pts if p&u==u);rhs=(-2*sum(t&u==u for t in offs))%mod
  eqs.add((bits,mod,rhs))
for bits,mod,rhs in sorted(eqs):
 if mod==2:
  v=false
  for b in bits:v=g_xor(v,b)
  add([v if rhs else -v])
 else:
  w=mod.bit_length()-1;bb=summ(list(bits));req((bb+[false]*w)[:w],rhs)
# Sparse 2D Walsh transform across W arms.
D=[fwht([[v,false] for v in row]) for row in C]
for j in range(14):req(D[j][0],a[j])
for h in range(1,32):
 A=[D[W.index((1,y))][h] if y!=1 else [false]*len(D[0][h]) for y in range(8)]
 B=[D[W.index((x,1))][h] if x!=1 else [false]*len(D[0][h]) for x in range(8)]
 A=fwht(A);B=fwht(B)
 for u in range(8):
  for v in range(8):
   x=A[v]+[A[v][-1]];y=B[u]+[B[u][-1]]
   if sg(u,1)<0:x=addmod([false]*len(x),[-b for b in x],-false)
   if sg(v,1)<0:y=addmod([false]*len(y),[-b for b in y],-false)
   z=addmod(x,y)
   base=20+2*sum(sg(h,t) for t in offs)
   sels=[var() for _ in range(3)];F.extend(CardEnc.equals(sels,1,vpool=V,encoding=EncType.seqcounter).clauses)
   for n,sel in enumerate(sels):req(z,(16*n-base)%(1<<len(z)),sel)
# Exact cube moment. TWW: both rare words in D, shifts1,2.
base=0;terms=[]
for t in offs:
 for j in range(14):
  base+=24*(32-8*a[j])
  for u in range(32):
   if u<(u^t):
    bit=g_and(C[j][u],C[j][u^t]);terms.extend([bit,bit]) # coefficient 768
# WWW: triples of W quotient labels with XOR zero, each 6 permutations.
for i in range(14):
 for j in range(i+1,14):
  for k in range(j+1,14):
   if (W[i][0]^W[j][0],W[i][1]^W[j][1])!=W[k]:continue
   base+=6*(-16*(a[i]*a[j]+a[i]*a[k]+a[j]*a[k])+4*32*(a[i]+a[j]+a[k])-32**2)
   for u in range(32):
    for v in range(32):terms.append(g_and(g_and(C[i][u],C[j][v]),C[k][u^v]))
reqc=47616-144*448-2304*2
assert (reqc-base)%384==0
goal=(reqc-base)//384;assert 0<=goal<=len(terms)
req(summ(terms),goal)
print('vars',V.top,'clauses',len(F.clauses),'moment terms',len(terms),'goal',goal,flush=True)
F.to_file('/tmp/q448-spectrum-full0.cnf')
S=Solver(name='cadical195',bootstrap_with=F);S.conf_budget(int(sys.argv[1]));st=time.monotonic();res=S.solve_limited();print('status',res,'seconds',time.monotonic()-st,S.accum_stats(),flush=True)
if res:
 m=set(S.get_model());B=[[int(v in m) for v in row]for row in C]
 for j in range(14):assert sum(B[j])==a[j]
 for h in range(1,32):
  p=sum(((-sg(h,z)+1)//2)<<i for i,z in enumerate(offs));v=tuple(sum(sg(h,z)*b for z,b in enumerate(row)) for row in B);assert v in spectra(T,False,p)
 print('verified actual subset relaxation',flush=True)
 import json;open('qcode24/experiments/q448-spectrum0-candidate.json','w').write(json.dumps(B))
S.delete()
