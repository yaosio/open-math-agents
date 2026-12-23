from importlib.machinery import SourceFileLoader
from pathlib import Path
from collections import deque
from math import gcd
s=SourceFileLoader('rank',str(Path(__file__).with_name('rank-two-block-search.py')) if Path(__file__).with_name('rank-two-block-search.py').exists() else 'lts-2015-dec23/rank-two-block-search.py').load_module()
p=17;q=101;F=6;a=9;cap=68*F*F;seen=set();todo=deque([(F,frozenset([p,q]),[])])
maximum=0;checks=0
while todo:
 C,used,path=todo.popleft();key=(C,used)
 if key in seen:continue
 seen.add(key)
 assert C%p and C%q
 # j bound for a receiver with external stock p^a times C: p^j<=(4 C^3 p^(a+1)).
 lim=4*C**3*p**(a+1);jmax=s.expcap(p,lim);maximum=max(maximum,jmax)
 for j in range(jmax+1):
  e=a+j;GP=s.sigpow(p,e)
  for r,k in s.fac(C*GP):
   if r in used:continue
   for b in range(1,k+1):
    checks+=1
    GR=s.sigpow(r,b);H=p**e*r**b;S=GP*GR;Z=C*p**a
    if Z*S%H:continue
    W=Z*S//H
    if gcd(W,p*q)==1:
     print('found q-first rank2 witness',C,path,((p,e),(r,b)),W);raise SystemExit
 for data,H,S,W in s.candidates(C,used,1):
  if W>cap or W%q==0:continue
  if W%p==0:print('p-steering at helper stage',W);raise SystemExit
  todo.append((W,used|frozenset(r for r,_ in data),path+[(data,H,S,W)]))
print('No q-first rank2 witness with q processed alone',len(seen),'states',checks,'companion powers',maximum,'max j')
