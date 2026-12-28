#!/usr/bin/env python3
"""Exact Boolean feasibility for the six C_y subsets in remaining Q384 profiles.
SAT results are scoped; SAT does NOT imply existence of stabilizer.
"""
from q384_parseval import *
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
import sys,time
idx=int(sys.argv[1]);T,x,P=cases[idx]
a=next(iter(values(T,x,0,True)));assert sum(a)==140-2*(6+(x!=-1))
offsets=[0,1,0,2,0,3] if idx==1 else [0,1,0,0,0,1]
V=IDPool();cnf=CNF()
def var():return V.id()
def add(c):cnf.append(c)
false=var();add([-false])
def gate_and(a,b):
 if a==false or b==false:return false
 o=var();add([-a,-b,o]);add([a,-o]);add([b,-o]);return o
def gate_xor(a,b):
 if a==false:return b
 if b==false:return a
 o=var()
 for aa,bb in ((a,b),(-a,-b)):add([aa,bb,-o])
 for aa,bb in ((a,-b),(-a,b)):add([aa,bb,o])
 return o
def gate_or(a,b):
 if a==false:return b
 if b==false:return a
 o=var();add([a,b,-o]);add([-a,o]);add([-b,o]);return o
def plus(A,B):
 out=[];carry=false
 for i in range(max(len(A),len(B))):
  a=A[i] if i<len(A) else false;b=B[i] if i<len(B) else false
  t=gate_xor(a,b);out.append(gate_xor(t,carry))
  carry=gate_or(gate_and(a,b),gate_and(t,carry))
 out.append(carry);return out
def summ(bits):
 if not bits:return [false]
 if len(bits)==1:return bits
 k=len(bits)//2;return plus(summ(bits[:k]),summ(bits[k:]))
def require(bits,n,cond=None):
 for k,v in enumerate(bits):add(([-cond] if cond else [])+[v if n>>k&1 else -v])
 assert n<(1<<len(bits))
C=[[var() for _ in range(64)] for y in range(6)]
for j in range(6):require(summ(C[j]),a[j])
# Propagation shortcuts: inverse Walsh on annihilator of offset subspace U.
if idx==1:
 for row in range(0,64,4):
  cnf.extend(CardEnc.equals([C[j][z] for j in (0,1) for z in range(row,row+4)],3,vpool=V,encoding=EncType.seqcounter).clauses)
  cnf.extend(CardEnc.equals([C[j][z] for j in (2,3,4,5) for z in range(row,row+4)],5,vpool=V,encoding=EncType.seqcounter).clauses)
else:
 for row in range(0,64,2):
  cnf.extend(CardEnc.equals([C[j][z] for j in range(6) for z in range(row,row+2)],2 if row==0 else 4,vpool=V,encoding=EncType.seqcounter).clauses)
# All C_y have XOR of points zero, via signed-single spectrum divisibility.
for j in range(6):
 for h in (1,2,4,8,16,32):
  xx=false
  for z in range(64):
   if z&h:xx=gate_xor(xx,C[j][z])
  add([-xx])

# Shared signed Walsh butterfly; widths grow by one each stage.
def addmod(A,B,carry=false):
 o=[]
 for a,b in zip(A,B):
  t=gate_xor(a,b);o.append(gate_xor(t,carry));carry=gate_or(gate_and(a,b),gate_and(t,carry))
 return o
def fwht(v):
 F=[[x,false] for x in v]
 for d in range(6):
  st=1<<d
  for i in range(0,64,2*st):
   for j in range(st):
    A=F[i+j];B=F[i+j+st]
    A=A+[A[-1]];B=B+[B[-1]]
    F[i+j]=addmod(A,B)
    F[i+j+st]=addmod(A,[-x for x in B],-false)
 return F
# Exact Ward divisibility constraints from low-error occupancy:
# all binary evaluation weights of multiset (C + two copies of T) divisible 8.
from itertools import combinations
Cpoints=[(((16+y)<<6)|z,C[j][z]) for j,y in enumerate(Q) for z in range(64)]
Tpoints=[(y<<6)|z for y,z in zip(T,offsets)]+([(16+x)<<6] if x!=-1 else [])
eqs=set()
for k in (1,2,3):
 modulus=1<<(4-k)
 for I in combinations(range(11),k):
  u=sum(1<<i for i in I);bits=tuple(v for z,v in Cpoints if z&u==u);rhs=(-2*sum(z&u==u for z in Tpoints))%modulus
  eqs.add((bits,modulus,rhs))
for bits,mod,rhs in sorted(eqs):
 if mod==2:
  v=false
  for x1 in bits:v=gate_xor(v,x1)
  add([v if rhs else -v])
 else:
  b=summ(list(bits));width=mod.bit_length()-1
  b=(b+[false]*width)[:width];require(b,rhs)
WHT=[fwht(v) for v in C]
for j in range(6):require(WHT[j][0],a[j])
for h in range(1,64):
 pat=sum(((-sg(h,z)+1)//2)<<i for i,z in enumerate(offsets))
 B=[v for v in values(T,x,pat,False) if all(abs(t)<=u and (t-u)%4==0 for t,u in zip(v,a))]
 assert B
 vs=[var() for v in B];cnf.extend(CardEnc.equals(vs,1,vpool=V,encoding=EncType.seqcounter).clauses)
 for sel,v in zip(vs,B):
  for j,t in enumerate(v):require(WHT[j][h],t%(1<<len(WHT[j][h])),sel)
# Exact third moment via TWW binary overlaps; TTT=0; TTW=0 or single pair.
base=0;over=[]
for t,z in zip(T,offsets):
 for j,y in enumerate(Q):
  if (y^t) not in Q:continue
  k=Q.index(y^t)
  base+=64-8*a[j] # sum over ordered pairs gives -8*size per coset
  if j<k:
   for u in range(64):over.append(gate_and(C[j][u],C[k][u^z]))
  elif j==k:
   # t=0 never occurs in remaining profiles
   raise AssertionError
req=47616-144*384-2304*(6+(x!=-1))
cnt=summ(over)
if x==-1:
 assert (req//24-base)%32==0 and req%24==0
 goal=(req//24-base)//32;require(cnt,goal)
else:
 # unique rare pair sum belongs to W, determine the actual C membership.
 tv=[(u<<6)|v for u,v in zip(T,offsets)]+[(16+x)<<6]
 p=[tv[i]^tv[j] for i in range(7) for j in range(i+1,7) if tv[i]^tv[j]>>6] if False else [tv[i]^tv[j] for i in range(7) for j in range(i+1,7) if ((tv[i]^tv[j])>>6)>=16 and (((tv[i]^tv[j])>>6)&15) in Q]
 assert len(p)==1
 w=p[0];b=C[Q.index((w>>6)&15)][w&63]
 # TTW contribution -384 if b=0, +1152 if b=1.
 for val in (0,1):
  v=req-(-384+1536*val)
  assert v%24==0
  if (v//24-base)%32:
   add([-b] if val else [b]) # that membership impossible
  else:require(cnt,(v//24-base)//32,b if val else -b)
print('case',idx,'vars',V.top,'clauses',len(cnf.clauses),'TWW base',base,'pairs',len(over),flush=True)
cnf.to_file('/tmp/q384-spectrum-ward-'+str(idx)+'.cnf')
solver=Solver(name='cadical195',bootstrap_with=cnf)
budget=int(sys.argv[2]);solver.conf_budget(budget)
st=time.monotonic();r=solver.solve_limited();print('status',r,'seconds',time.monotonic()-st,solver.accum_stats(),flush=True)
if r:
 m=set(solver.get_model());A2=[[int(v in m) for v in w] for w in C]
 for j in range(6):assert sum(A2[j])==a[j]
 for h in range(1,64):
  pat=sum(((-sg(h,z)+1)//2)<<i for i,z in enumerate(offsets));v=tuple(sum(sg(h,z)*A2[j][z] for z in range(64)) for j in range(6));assert v in values(T,x,pat,False)
 print('verified actual subset relaxation',flush=True)
 import json
 open('qcode24/experiments/q384-spectrum-'+str(idx)+'-candidate.json','w').write(json.dumps(A2))
solver.delete()
