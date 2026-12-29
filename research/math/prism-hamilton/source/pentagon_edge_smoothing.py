"""Finite neighborhood diagnostic: remove two adjacent pentagon vertices, both planar smoothings."""
from local_replacement import sig
from collections import Counter
import time
# q2,q3,q4 = 0,1,2 ; a0,a1=3,4; q0,q1=5,6. Same seven ports on both fragments.
p=[0,1,2,3,3,4,4]
L=[(0,1),(1,2),(2,5),(5,6),(6,0),(5,3),(6,4)]
S=[[(0,1),(1,2),(0,2),(3,4)],[(0,1),(1,2),(2,3),(0,4)]]
def colors(s):return frozenset(v for pair in s[0] for v in pair)
start=time.monotonic();long,n=sig(L,p,7);lc=set(map(colors,long));print('long',len(long),'colors',len(lc),'nodes',n,'sec',time.monotonic()-start,flush=True)
for i,edges in enumerate(S):
 short,n=sig(edges,p,5);same=set(short)&set(long);none={s for s in short if colors(s) not in lc};print('short',i,'states',len(short),'identical',len(same),'no fixed-port coloring',len(none),'nodes',n,'sec',time.monotonic()-start,flush=True)
