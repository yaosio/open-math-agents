"""Exact synthesis for hard small partial goals in one-precondition/one-effect
planning via token-layer regression DAG (token count nonincreasing).
For k=2 there are only 1+2n+4*C(n,2)=99 consistent requirements at n=7.
Terminal negative-only requirements are absorbing. Exact rank/mark constraints
prove minimum regression distance to ANY terminal; BFS independently verifies.
"""
import argparse,collections,itertools,time,os
from pysat.solvers import Solver
from pysat.formula import CNF,IDPool
from rank_sat import bfs,outlit
from regression_search import forward
def encode(n,mask,bits,L,base=None):
  k=mask.bit_count();root=sum(1<<(2*i+(bits>>i&1))for i in range(n)if mask>>i&1)
  nodes=[0]
  for m in range(1,1<<n):
    if m.bit_count()>k:continue
    z=m
    while True:
      nodes.append(sum(1<<(2*i+(z>>i&1))for i in range(n)if m>>i&1))
      if z==0:break
      z=(z-1)&m
  nodes=sorted(set(nodes));ix={R:i for i,R in enumerate(nodes)};N=len(nodes);start=ix[root];pos=sum(1<<(2*i+1)for i in range(n));ends={j for j,R in enumerate(nodes)if not R&pos}
  V=IDPool();F=CNF();T=V.id('true');F.append([T])
  def AND(*xs):
    if not xs:return T
    if len(xs)==1:return xs[0]
    z=V.id();F.extend([[-z,x]for x in xs]);F.append([z]+[-x for x in xs]);return z
  def OR(*xs):return -AND(*[-x for x in xs])
  def XOR(a,b):
    z=V.id();F.extend([[-a,-b,-z],[a,b,-z],[a,-b,z],[-a,b,z]]);return z
  A={(p,e):V.id(('a',p,e))for p in range(2*n)for e in range(2*n)if p!=e}
  if base is not None:
    for a,v in A.items():F.append([v if a in base else -v])
  else:
    for e in range(2*n):
      un=A[e^1,e]
      for i in range(n):
        if i!=e//2:
          a,b=A[2*i,e],A[2*i+1,e];F.extend([[-un,-a],[-un,-b],[-a,-b]])
  W=(N-1).bit_length();R=[[V.id(('rank',u,j))for j in range(W)]for u in range(N)];M=[V.id(('marked',u))for u in range(N)]
  def ge(r,c,g=T):
    for j in range(W):
      if c>>j&1:F.append([-g,r[j]]+[r[h]for h in range(j+1,W)if not(c>>h&1)])
  def le(r,c):
    for j in range(W):
      if not(c>>j&1):F.append([-r[j]]+[-r[h]for h in range(j+1,W)if c>>h&1])
  F.append([M[start]]);F.extend([[-x]for x in R[start]])
  for u in range(N):
    le(R[u],N-1)
    # All unmarked vertices receive maximal rank.
    for j,x in enumerate(R[u]):F.append([M[u],x if (N-1)>>j&1 else -x])
  F.append([M[u]for u in ends])
  for u in ends:ge(R[u],L)
  plus=[];over=[]
  for u in range(N):
    carry=T;res=[]
    for x in R[u]:res.append(XOR(x,carry));carry=AND(x,carry)
    plus.append(res);over.append(carry)
  pred=[[]for _ in range(N)];links=0
  for i,u in enumerate(nodes):
    if i in ends:continue
    edges=collections.defaultdict(list)
    for e in range(2*n):
      if not(u>>e&1):continue
      v0=u^(1<<e)
      for p in range(2*n):
        if p==e or v0>>(p^1)&1:continue
        v=v0|1<<p
        if v in ix and ix[v]!=i:edges[ix[v]].append(A[p,e])
    links+=len(edges)
    for j,rules in edges.items():
      enabled=OR(*rules);F.append([-M[i],-enabled,M[j]])
      prefix=T
      for bit in range(W-1,-1,-1):
        x=R[j][bit];y=plus[i][bit];F.append([-enabled,over[i],-prefix,-x,y])
        if bit:prefix=AND(prefix,-XOR(x,y))
      if j!=start:
        flag=V.id(('pred',i,j));pred[j].append(flag);F.extend([[-flag,enabled],[-flag,M[i]],[-flag,M[j]],[-flag,-over[i]]])
        for x,y in zip(R[j],plus[i]):F.extend([[-flag,-x,y],[-flag,x,-y]])
  for j in range(N):
    if j!=start:F.append([-M[j]]+pred[j])
  print('regression nodes',N,'links',links,'variables',F.nv,'clauses',len(F.clauses),flush=True)
  return A,F
def run(n,mask,bits,L,base=None):
 t=time.monotonic();A,F=encode(n,mask,bits,L,base)
 with Solver(name='cadical195',bootstrap_with=F.clauses)as s:
  yes=s.solve();print('SAT verdict',yes,'seconds',time.monotonic()-t,'stats',s.accum_stats(),flush=True)
  if yes:
   model={x for x in s.get_model()if x>0};act={a for a,v in A.items()if v in model}
   d,_,_=forward(n,act,mask,bits);assert d is not None and d>=L
   fd,g,_=bfs(n,act)
   print('verified partial',d,'full diameter',fd[g],'actions',len(act),'goal',g,flush=True)
   print(' '.join(outlit(p)+'>'+outlit(e)for p,e in sorted(act)),flush=True)
   if n==7 and fd[g]>=51:
    with open('answer-regression.txt','w')as f:
     print('vars 7',file=f)
     for p,e in sorted(act):print('action',outlit(p),outlit(e),file=f)
     print('start 0000000',file=f);print('goal',format(g,'07b')[::-1],file=f)
   else:
    with open(f'partial-regression-{n}-{mask}-{bits}-{d}.txt','w')as f:
     print(' '.join(f'{p},{e}'for p,e in sorted(act)),file=f)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=7);p.add_argument('--mask',type=int,default=3);p.add_argument('--bits',type=int,default=1);p.add_argument('--L',type=int,default=23);p.add_argument('--control',action='store_true');x=p.parse_args();a=None
 if x.control:
  old={tuple(map(int,z.split(',')))for z in open('lift-high49.txt').readline().split()};p={6:0,2:1};p.update(dict(zip([i for i in range(7)if i not in p],range(2,7))))
  a={(2*p[l//2]+l%2,2*p[r//2]+r%2)for l,r in old};print('control expected',forward(7,a,3,1)[0],flush=True)
 run(x.n,x.mask,x.bits,x.L,a)
