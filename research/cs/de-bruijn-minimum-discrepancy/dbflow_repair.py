"""Choose exactly one lifted edge per word, minimize node imbalance.
Unlike sequence annealing, every candidate already covers every n-word
exactly once and lies inside one globally compatible discrepancy box.
"""
from dbbox_general import graph,offsets
from pathlib import Path
import json,sys
n,k=map(int,sys.argv[1:3]); mode=sys.argv[3]
V,E=graph(k,n,offsets(k,n,mode))
L=k**n
with open(f'dbflow-{n}-{k}-{mode}.in','w') as f:
 print(len(V),len(E),L,file=f)
 for v,w,l,a in E:print(v,w,l,a,file=f)
