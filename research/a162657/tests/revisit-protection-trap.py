"""Find an exact small trap for the universal safe-strategy claim.
Use all row jumps, including reversing, as given by the interval theorem."""
from importlib.machinery import SourceFileLoader
from collections import defaultdict,deque
from math import gcd
import json
b=SourceFileLoader("b","revisit-reversible-protection.py").load_module()
def find(n):
    P=tuple(p for p,_ in b.fac(n));start=(n,());Q=deque([start]);pred={start:None};incoming=defaultdict(list);wins=set()
    while Q:
        x=Q.popleft();Z,R=x
        if gcd(n,Z)==1:wins.add(x)
        for y,mv in b.neighbors_all(Z,R):
            U,_=y
            if any(Z%p and U%p==0 for p in P):continue
            incoming[y].append(x)
            if y not in pred:pred[y]=(x,mv);Q.append(y)
        if len(pred)>30000:return None
    q=deque(wins);good=set(wins)
    while q:
        for x in incoming[q.popleft()]:
            if x not in good:good.add(x);q.append(x)
    bad=set(pred)-good
    if not bad:return None
    x=min(bad,key=lambda x:(x[0],len(x[1]),x[1]));state=x;path=[]
    while pred[x] is not None:
        old,move=pred[x];path.append((move,x[0]));x=old
    return dict(n=n,state=state,states=len(pred),bad=len(bad),path=path[::-1],safe_moves=[(y,mv) for y,mv in b.neighbors_all(*state) if not any(state[0]%p and y[0]%p==0 for p in P)])
for n in [6,10,12,15,18,20,21,24,30,36,42,60,90,210,2310]:
    r=find(n)
    if r:print(json.dumps(r),flush=True);break
