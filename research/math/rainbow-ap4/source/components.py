#!/usr/bin/env python3
"""Component criterion for completing two fixed color classes. Exact arithmetic.
No assertion for non-prime moduli; all tests use p>3 prime.
"""
from collections import Counter
from itertools import combinations,product

def completions(p,a,b):
    inv2=pow(2,-1,p);inv3=pow(3,-1,p)
    return ((2*b-a,3*b-2*a),(2*a-b,3*a-2*b),(2*a-b,2*b-a),
            ((a+b)*inv2,(3*b-a)*inv2),((a+b)*inv2,(3*a-b)*inv2),
            ((2*a+b)*inv3,(a+2*b)*inv3))

def comps(p,A,B):
    A=set(A);B=set(B);assert A.isdisjoint(B)
    E=set(range(p))-A-B;parent=list(range(p));sz=[1]*p
    def root(x):
        while parent[x]!=x: parent[x]=parent[parent[x]];x=parent[x]
        return x
    for a in A:
        for b in B:
            for x,y in completions(p,a,b):
                x%=p;y%=p
                if x not in E or y not in E:continue
                u=root(x);v=root(y)
                if u!=v:
                    if sz[u]<sz[v]:u,v=v,u
                    parent[v]=u;sz[u]+=sz[v]
    blocks={}
    for x in E:blocks.setdefault(root(x),set()).add(x)
    return sorted(blocks.values(),key=lambda s:-len(s))

def possible_sizes(blocks):
    bits=1
    for b in blocks:bits|=bits<<len(b)
    return bits

def brute_edges(p,A,B):
    A=set(A);B=set(B);E=set(range(p))-A-B
    edges=set()
    for x in range(p):
      for d in range(1,p):
        ap={(x+i*d)%p for i in range(4)}
        if len(ap&A)==len(ap&B)==1 and len(ap&E)==2:
            edges.add(tuple(sorted(ap&E)))
    return edges

def calibration():
    from random import Random
    rng=Random(20261229)
    for p in (5,7,11,13,17,19,23,29):
      for _ in range(16):
        v=list(range(p));rng.shuffle(v);q=p//4;A=set(v[:q]);B=set(v[q:2*q]); E=set(v[2*q:]);
        calc=set()
        for a in A:
          for b in B:
            for x,y in completions(p,a,b):
              x%=p;y%=p
              if {x,y}<=E:calc.add(tuple(sorted((x,y))))
        assert calc==brute_edges(p,A,B)
    print('Six-completion formula matches independent AP enumeration on 128 controls.')

def interval_diagnostics():
    from sympy import primerange
    for p in (list(primerange(5,43))+[43,53,67,83,101,127,151,199,251]):
        q=p//4;minmax=p;best=None;feasible=0
        for a,b in product((q,q+1),repeat=2):
          for k in range(a,p-b+1):
            C=comps(p,range(a),range(k,k+b)); lengths=[len(s) for s in C];
            target=p-a-b;poss=possible_sizes(C);
            ok=any(0<=target-c and target-c in (q,q+1) and ((poss>>c)&1) for c in (q,q+1))
            feasible+=int(ok)
            if lengths[0]<minmax:minmax=lengths[0];best=(a,b,k,lengths)
        print('p',p,'q',q,'min largest',minmax,'best',best,'balanced completions',feasible,flush=True)
if __name__=='__main__':calibration();interval_diagnostics()
