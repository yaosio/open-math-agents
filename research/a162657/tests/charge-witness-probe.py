"""Exploratory rank-two witness menu for one-prime n, using the existing
proved-bound candidate generator. Timeouts are inconclusive; positives
are exact checked by recomputing the factorization-based sigma."""
from importlib.machinery import SourceFileLoader
from math import gcd
import json,signal
s=SourceFileLoader('tight','lts-2045-dec23/tight-rank-two-search.py').load_module()
def val(p,x):
 k=0
 while x%p==0:x//=p;k+=1
 return k
def search(p,q,b,seconds=20):
 n=q**b;gate=next(i for i in range(1,q+1) if s.G(p,i-1)%q==0)
 seen=set();menus={};count=0;path=[]
 def visit(Z,used):
  nonlocal count
  assert Z<=68*n*n
  key=Z,used
  if key in seen:return False
  seen.add(key);count+=1
  if gcd(n,Z)==1:
   charge=val(p,Z)%gate
   if charge not in menus:
    m=sg=1
    for _,H,S,_ in path:m*=H;sg*=S
    assert n*sg==m*Z and m//gcd(m,sg)==n and m%p
    menus[charge]={'m':m,'sigma':sg,'credit':val(p,sg),'path':list(path)}
    if len(menus)>1:return True
  if any(n%x==0 and Z%x==0 for x in used):return False
  for fn in (s.single,s.cyc_candidates):
   for data,H,S,W in fn(Z,used,n):
    if H%p==0:continue
    assert Z*S==W*H and W>Z
    path.append((data,H,S,W))
    if visit(W,used|frozenset(x for x,_ in data)):return True
    path.pop()
  return False
 def timeout(*_):raise TimeoutError
 signal.signal(signal.SIGALRM,timeout);signal.alarm(seconds)
 try:status='two_witnesses' if visit(n,frozenset()) else 'no second rank2 residue in searched class'
 except TimeoutError:status='INCOMPLETE'
 finally:signal.alarm(0)
 return dict(p=p,q=q,b=b,gate=gate,status=status,states=count,menu=menus)
if __name__=='__main__':
 for p,q,b in [(17,101,1),(13,31,1),(13,31,2),(19,37,1),(31,61,1),(37,73,1),(17,41,2),(17,43,2),(13,193,4),(17,101,3)]:
  print(json.dumps(search(p,q,b)),flush=True)
