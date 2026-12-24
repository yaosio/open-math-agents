"""Directed block deletion versus reversible single-row reachability.
Exact component for a few pre-existing small structural test cases.
No broad scan and no completeness assertion on timeout."""
from importlib.machinery import SourceFileLoader
from collections import deque
from math import gcd
from itertools import combinations
import json,time
b=SourceFileLoader("b","revisit-reversible-witness.py").load_module()
def test(n,budget=20):
    t=time.monotonic();start=(n,());Q=deque([start]);seen={start:None}
    while Q:
        if time.monotonic()-t>budget:return dict(n=n,status='timeout',states=len(seen))
        x=Q.popleft()
        for y,mv in b.neighbors(*x):
            if y not in seen:seen[y]=(x,mv);Q.append(y)
    for (Z,R) in seen:
        if len(R)<3:continue
        aux=[(p,e) for p,e in R if n%p!=0]
        for k in range(2,len(aux)+1):
            for hs in combinations(aux,k):
                H=A=1
                for p,e in hs:H*=p**e;A*=b.G(p,e+1)
                g=gcd(H,A)
                num=A//g;den=H//g
                if Z%num:continue
                W=Z//num*den
                S=tuple(v for v in R if v not in hs)
                if (W,S) in seen:continue
                old=(Z,R);path=[]
                while seen[old] is not None:
                    prior,mv=seen[old];path.append((mv,old[0]));old=prior
                return dict(n=n,status='strict extension',states=len(seen),before=[Z,R],after=[W,S],removed=hs,H=H,path=path[::-1],accept=gcd(n,W)==1)
    return dict(n=n,status='no extension in component by off-target whole-block deletions',states=len(seen))
for n in [6,10,18,90,96,210]:
    r=test(n,10);print(json.dumps(r),flush=True)
    if r['status']=='strict extension':break
