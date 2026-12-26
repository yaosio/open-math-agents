"""Exact tiny half-period A_{h-1}, A_h core search. Only five
possible same-tail translated switches; test all 31 nonempty subsets
by independent cycle buffer feasibility, not word enumeration."""
import itertools,json,sys
from db_A_pair_gadget import orbit,encode,decode
from db_reservoir_domains import comps
def solve(n):
 assert n%2==0;h=n//2;k=5;m=k**(n-1);F=lambda s:s%m*k+(s//m+1)%k
 A=orbit(n,h-1);B=orbit(n,h);assert len(A)==5*n and len(B)==5*h
 t=h;trans=lambda s,a:encode([(x+a)%5 for x in decode(s,n)])
 pairs=[(trans(A[t],q),trans(B[t%len(B)],q))for q in range(5)]
 assert all(s%m==u%m for s,u in pairs)
 vec=list(comps(5,5));valid=0;counts={}
 for mask in range(1,32):
  pp={s:F(s)for s in A+B}
  for i,(s,u)in enumerate(pairs):
   if mask>>i&1:pp[s],pp[u]=pp[u],pp[s]
  rem=set(pp);cycles=[]
  while rem:
   a=min(rem);q=[a];rem.remove(a);b=pp[a]
   while b!=a:q.append(b);rem.remove(b);b=pp[b]
   cycles.append(q)
  choices=[];buf={}
  for q in cycles:
   ok=[]
   for initial in vec:
    z=list(initial);dd={};safe=True
    for s in q:
     if min(z)<0 or sum(z)!=5:safe=False;break
     H=[decode(s,n).count(a)+z[a]for a in range(5)]
     if any(x>n for x in H)or any(not 2<=H[a]+H[(a+1)%5]<=n+2 for a in range(5)):safe=False;break
     dd[s]=tuple(z);z[(s//m+1)%5]+=1;z[pp[s]%5]-=1
    if safe and tuple(z)==initial:ok.append(dd)
   if not ok:break
   choices.append(len(ok));buf.update(ok[0])
  if len(choices)==len(cycles):
   print('VALID',n,'mask',mask,'cycles',list(map(len,cycles)),'placements',choices,flush=True);valid+=1
   json.dump({'buffers':buf,'next':pp,'cycles':cycles},open(f'dbhalfcore-{n}-{mask}.json','w'))
 print(n,'valid subsets',valid,flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]or[6,8,10,12]):solve(n)
