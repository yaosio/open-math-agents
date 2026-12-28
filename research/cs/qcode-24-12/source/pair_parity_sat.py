#!/usr/bin/env python3
"""Exact Boolean relaxation of unordered-pair parity using augmentation algebra."""
from pair_parity import anf
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
import time,sys
mode=int(sys.argv[1]);idx=int(sys.argv[2])
if mode==384:
 from q384_parseval import cases,values,Q,sg
 T,x,P=cases[idx];offsets=[0,1,0,2,0,3] if idx==1 else [0,1,0,0,0,1];d=6;m=5
 A=sorted(values(T,x,0,True))
 def vals(p,zero):return values(T,x,p,zero)
 def nf(v,p,z):
  y=[]
  for l in range(32):
   a=20+2*sum((-1 if p>>i&1 else 1)*sg(l,t) for i,t in enumerate(T))+(2*sg(l,16+x) if x!=-1 else 0)+sum((c-16*z)*sg(l,16+y) for c,y in zip(v,Q))
   assert a%16==0;n=a//16-3*(z and l==0);assert 0<=n<=2
   y.append((n&1)^(z and l==0))
  return anf(y)
 omega=[(1<<10)|(1<<6)|(1<<7),(1<<10)|(1<<8)|(1<<9)]
else:
 from q448_spectra import cases,spectra,W,sg
 T,offsets=cases[idx];d=5;m=6;A=sorted(spectra(T,True))
 def vals(p,zero):return spectra(T,zero,p)
 def nf(v,p,z):
  y=[]
  for l in range(64):
   u=l&7;k=l>>3
   a=20+2*sum((-1 if p>>i&1 else 1)*sg(u,t[0])*sg(k,t[1]) for i,t in enumerate(T))+sum((c-8*z)*sg(u,t[0])*sg(k,t[1]) for c,t in zip(v,W))
   assert a%16==0;n=a//16-3*(z and l==0);assert 0<=n<=2
   y.append((n&1)^(z and l==0))
  return anf(y)
 omega=[7<<5,7<<8]
# degree6 group-algebra element divided square of omega
lead={a^b for i,a in enumerate(omega) for b in omega[i+1:] if not a&b}
# degree7 image of multiplication by omega on fourth exterior power
ALL=(1<<11)-1
M4=[u for u in range(1<<11) if u.bit_count()==4]
idx4={u:i for i,u in enumerate(M4)}
basis={}
for w in M4:
 v=0
 for o in omega:
  if not w&o:v^=1<<idx4[ALL^(w|o)]
 while v and v.bit_length()-1 in basis:v^=basis[v.bit_length()-1]
 if v:basis[v.bit_length()-1]=v
# orthogonal complement parity check basis for image
def complete(x):
 for j,v in sorted(basis.items()):
  if (x&v).bit_count()%2:x^=1<<j
 return x
checks=[complete(1<<i) for i in range(len(M4)) if i not in basis]
base4=sum(1<<i for i,u in enumerate(M4) if sum((u&(ALL^o))==u for o in lead)%2)
print('mode',mode,'case',idx,'degree4 image rank',len(basis),'checks',len(checks),flush=True)
for a in A:
 F=CNF();V=IDPool();zero=V.id();F.append([-zero])
 def xor_pair(a,b):
  if a==zero:return b
  if b==zero:return a
  o=V.id();F.extend([[a,b,-o],[-a,-b,-o],[a,-b,o],[-a,b,o]]);return o
 def xor(lst):
  o=zero
  for b in lst:o=xor_pair(o,b)
  return o
 N=1<<d;L=1<<m;tb=[[0]*L for h in range(N)]
 known=nf(a,0,True)
 for l in range(L):tb[0][l]=-zero if known[l] else zero
 cache={}
 for h in range(1,N):
  p=sum(((-sg(h,z)+1)//2)<<i for i,z in enumerate(offsets))
  if p not in cache:
   cache[p]=sorted({tuple(nf(v,p,False)) for v in vals(p,False) if all(abs(t)<=c and (t-c)%(4 if mode==384 else 2)==0 for t,c in zip(v,a))})
  patterns=cache[p];assert patterns
  # include only changing coefficients in table.
  B=[V.id() for _ in patterns];F.extend(CardEnc.equals(B,1,vpool=V,encoding=EncType.seqcounter).clauses)
  for l in range(L):
   qs={v[l] for v in patterns}
   if len(qs)==1:tb[h][l]=-zero if next(iter(qs)) else zero
   else:
    v=V.id();tb[h][l]=v
    for sel,patt in zip(B,patterns):F.append([-sel,v if patt[l] else -v])
 # ANF across D variables using Möbius network.
 for bit in range(d):
  for h in range(N):
   if h>>bit&1:
    for l in range(L):tb[h][l]=xor_pair(tb[h][l],tb[h^(1<<bit)][l])
 for h in range(N):
  for l in range(L):
   u=h|(l<<d);deg=u.bit_count()
   if deg>=5:
    b=sum((u&(ALL^o))==u for o in lead)%2
    F.append([tb[h][l] if b else -tb[h][l]])
 # parity checks on degree4 image
 for z in checks:
  bits=[tb[u&(N-1)][u>>d] for i,u in enumerate(M4) if z>>i&1]
  b=(z&base4).bit_count()%2;o=xor(bits);F.append([o if b else -o])
 print('sizes',a,'table',[(p,len(v)) for p,v in cache.items()],'vars',V.top,'clauses',len(F.clauses),flush=True)
 solver=Solver(name='cadical195',bootstrap_with=F);solver.conf_budget(200000);st=time.monotonic();res=solver.solve_limited();print('status',res,'seconds',time.monotonic()-st,solver.accum_stats(),flush=True)
 if res is False:F.to_file('/tmp/q-pair-parity-'+str(mode)+'-'+str(idx)+'.cnf')
 solver.delete()
