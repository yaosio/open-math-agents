#!/usr/bin/env python3
"""Structured search for 8 affine 2-planes of 4 positive flips in distinct MM y-fibers.
Necessary matching count depends only on their annihilator planes P_i, not y positions or offsets.
"""
import numpy as np
from itertools import combinations
P=sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,64),2)})
assert len(P)==651
U=np.arange(64);par=np.array([i.bit_count()%2 for i in range(64)])
mat=np.array([(par[U&a]==0)&(par[U&b]==0) for a,b,c in P],dtype=np.uint16)
np.savez('/tmp/mm-planes.npz',planes=np.array(P),incidence=mat)
