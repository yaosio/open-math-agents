"""Exact seven-orbit core arithmetic. Four twisted cycles, three joining
orbits with constant depths, and six additional disjoint switches.
The identities are parameterized by length n, not found anew by search.
"""
from quaternary_template import calc
def seven_core(n):
 assert n>=4
 m=4**(n-1);F=lambda s:s%m*4+(s//m+1)%4
 d,p,_=calc(n)
 for s in d:p.setdefault(s,F(s))
 lab={}
 for seed in [0,4,8,12,3,16,19]:
  s=seed
  for i in range(4*n):lab[seed,i//n,i%n]=s;s=F(s)
 assert len(set(lab.values()))==len(lab)==28*n
 for seed,depth in [(3,3),(16,3),(19,2)]:
  for q in range(4):
   for r in range(n):
    s=lab[seed,q,r];d[s]=depth;p[s]=F(s)
    digits=set();z=s
    for _ in range(n):digits.add(z%4);z//=4
    assert not(len(digits)==1 and depth in digits)
    assert not digits|{depth}<={0,1}
    assert not digits|{depth}<={1,2}
 edges=[((0,2,n-1),(3,2,n-1)),((12,2,n-1),(3,3,0)),
        ((4,2,0),(16,1,n-1)),((0,2,n-3),(16,2,n-3)),
        ((4,1,0),(19,0,n-1)),((3,1,n-3),(19,1,n-3))]
 for a,b in edges:
  u,v=lab[a],lab[b]
  assert u%m==v%m and d[u]==(v//m+1)%4 and d[v]==(u//m+1)%4
  assert p[u]==F(u) and p[v]==F(v)
  p[u],p[v]=p[v],p[u]
 s=0;seen=set()
 while s not in seen:seen.add(s);s=p[s]
 assert len(seen)==len(p)==28*n and s==0
 return d,p,lab
if __name__=='__main__':
 for n in range(4,101):
  d,p,_=seven_core(n)
 print('seven orbit core checked n4..100')
