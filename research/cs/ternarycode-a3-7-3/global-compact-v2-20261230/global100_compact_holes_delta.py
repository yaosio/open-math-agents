"""Compact model optional exact uncovered-point parity propagation.
Every hole iff no selected center in radius-one ball, cardinality687.
Independent 1094 sparse GF2 checks from A^2=A mod2.
"""
import json,sys,itertools
from cnf_counter import CNF
from hole_parity_cuts import apply_holes
d=json.load(open(sys.argv[1]));C=CNF(d["nv"]);W=list(itertools.product(range(3),repeat=7));X={w:i+1 for i,w in enumerate(W)}
H=apply_holes(C,X,687)
C.dump(sys.argv[2]);json.dump(dict(nv=C.n,nc=len(C.C),holes=H),open(sys.argv[2]+".meta","w"))
print("hole parity delta",C.n-d['nv'],"vars",len(C.C),"clauses")
