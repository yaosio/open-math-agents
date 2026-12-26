"""Cyclic metric box family + pure-run path selectors; try low-state classes
first, keeping exact expanded witnesses only."""
import sys,time,numpy as np,itertools,json
from dbflow_cyclic_boxes_even import boxes
import dbflow_voltage_matching as pure
from dbflow_voltage_fast import qgraph_fast
pure.qgraph=qgraph_fast
n=int(sys.argv[1]);k=int(sys.argv[2]);budget=int(sys.argv[3]);limit=int(sys.argv[4]);st=time.perf_counter()
B=list(boxes(k,n));print('classes',len(B),flush=True)
# count admissible anchored potential vectors with packed bitset intersections.
X=np.array(list(itertools.product(range(n+1),repeat=k-1)),dtype=np.int8)
P=list(itertools.combinations(range(k-1),2));masks=[]
for a,b in P:
    d=X[:,a]-X[:,b];masks.append([int.from_bytes(np.packbits((d>=-t)&(d<=n-t),bitorder='little').tobytes(),'little')for t in range(n+1)])
full=(1<<len(X))-1
def rank(item):
    C,T=item;y=full
    for i,(a,b)in enumerate(P):y&=masks[i][int(T[a,b])]
    return y.bit_count()
for C,T in sorted(B,key=rank)[:limit]:
    print('start',C,'potentials',rank((C,T)),flush=True)
    w,r,stats=pure.solve(k,n,C,budget)
    print(n,k,C,r,stats,'time',round(time.perf_counter()-st,3),flush=True)
    if w:json.dump({'C':C,'word':w},open(f'dbflow-voltage-matching-family-{n}-{k}.json','w'));break
    if time.perf_counter()-st>240:break
