#!/usr/bin/env python3
from projective import *
from pathlib import Path
import sys
H={}
squares={mul(a,a) for a in range(1,9)}
for a,b,c,d in itertools.product(range(9),repeat=4):
    det=add(mul(a,d),neg(mul(b,c)))
    if not det:continue
    v=tuple(div(add(mul(a,x),b),add(mul(c,x),d)) for x in range(9))+(div(a,c),)
    H[v]=(0 if det in squares else 1,0)
f=tuple(mul(mul(x,x),x) for x in range(9))+(9,)
for v,(a,b) in list(H.items()):H[comp(v,f)]=(a,1)
assert len(H)==1440
for name,fn in [('pgamma',lambda a,b:True),('pgl',lambda a,b:b==0),('psigma',lambda a,b:a==0),('twisted',lambda a,b:a==b),('psl',lambda a,b:a==b==0)]:
    G=sorted(v for v,(a,b) in H.items() if fn(a,b))
    print(name,len(G))
    Path(sys.argv[1]+name+'.txt').write_text(''.join(''.join(map(str,g))+'\n' for g in G))
