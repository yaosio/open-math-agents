"""Targeted helper-bank search for a smaller certificate of the
existing 17^8*101 lift. F=G_17(10)/101; q-row output is unused.
No failure claim beyond explicit timeout."""
from importlib.machinery import SourceFileLoader
from collections import deque
import time,json
b=SourceFileLoader("b","revisit-reversible-witness.py").load_module()
F=b.G(17,10)//101
start=(F,());Q=deque([start]);seen={start:None};t=time.monotonic()
while Q:
    if time.monotonic()-t>45:
        print(json.dumps(dict(status='timeout',states=len(seen))));break
    x=Q.popleft();Z,R=x
    if Z%17==0 and Z%17**2 and Z%101==0 and Z%101**2:
        H=S=1
        for p,e in R:H*=p**e;S*=b.G(p,e+1)
        assert F*S==H*Z
        print(json.dumps(dict(F=F,H=H,sigma=S,Z=Z,rows=R,states=len(seen))));break
    opts=[]
    for y,mv in b.neighbors(Z,R):
        p,d=mv
        if p in [17,101] or y in seen:continue
        # Prefer avoiding additional q credit entirely.
        # keep target q-credit available (do not spend q)
        opts.append((y,mv))
    for y,mv in sorted(opts,key=lambda t:((t[0][0]%17!=0),len(t[0][1]),t[0][0])):
        seen[y]=(x,mv);Q.append(y)
else:print(json.dumps(dict(status='no path',states=len(seen))))
