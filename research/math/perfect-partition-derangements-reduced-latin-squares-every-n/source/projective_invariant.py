#!/usr/bin/env python3
"""Exact discriminant-product residue invariant for the GF(9) projective line."""
import array,collections,math,sys
from pathlib import Path
def mul(x,y):
    return (x%3*y%3+2*(x//3)*(y//3))%3+3*((x%3*(y//3)+(x//3)*(y%3))%3)
def sub(x,y):
    return ((x%3-y%3)%3)+3*((x//3-y//3)%3)
LOG={v:i for i,v in enumerate([1,4,6,7,2,8,3,5])}
assert all(mul(v,4)==w for v,w in zip(LOG,list(LOG)[1:]+[1]))
def chi(p):
    return sum(LOG[1 if x==9 else 2 if y==9 else sub(x,y)] for x,y in enumerate(map(int,p)))%8
def rank(p):
    return sum((int(x)-sum(y<x for y in p[:i]))*math.factorial(9-i) for i,x in enumerate(p))
def check_block(l):
    a=l.split()
    assert len(a)==9
    assert sum(map(chi,a))%8==0
def remainder(reps,ids,blocks):
    o={int(x[0]):(x[1],int(x[3])) for l in open(reps) if (x:=l.split())}
    v=array.array('i');v.fromfile(open(ids,'rb'),math.factorial(10))
    used=set()
    for l in open(blocks):
        if l.startswith('#') or not l.strip():continue
        check_block(l)
        z={v[rank(p)] for p in l.split()}
        assert not z&used
        used|=z
    rem=[(i,chi(p),z) for i,(p,z) in o.items() if i not in used]
    assert all(z==1 for i,x,z in rem),"Non-generic orbits remain"
    total=sum(x for i,x,z in rem)%8
    print("generic remainder",len(rem),"residue distribution",dict(sorted(collections.Counter(x for i,x,z in rem).items())),"sum modulo 8",total)
    print("Residue obstruction to completing these reserved blocks." if total else "Residue budget passed; not a sufficiency proof.")
    return total
if __name__=='__main__':
    remainder(*sys.argv[1:4])
