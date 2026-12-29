#!/usr/bin/env python3
"""Finite compression diagnostic for arbitrary large weighted Vega graphs.

All weights normalized to sum 1. The reduction assumes a failed pair criterion
(union >= 1/2, overlap >= tau), k >= 9, and the forced unique heavy atoms.
Compress unmarked positions between 0,last and 3 heavy indices into one bucket.
Exact neighborhoods: all r,b positions (first/last original representative),
marked g positions, all outer vertices. Compressed degree constraints are valid
lower-bound relaxations; unmarked g neighborhoods may overcount original.
Numerical feasibility only, no exact certificate claimed by this script.
"""
import itertools
import argparse
import json
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import lil_matrix

TAU = .126
ZMAX = 3 * TAU / 23
TAU_Q = Fraction(63,500)
ZMAX_Q = 3*TAU_Q/23

def exact_rhs(v):
    # The rational inequality generator uses only these explicitly known
    # constants. Do not accept an arbitrary floating reconstruction.
    constants=[-Fraction(1,3),TAU_Q,ZMAX_Q,-(Fraction(1,3)-2*TAU_Q),
               2*TAU_Q,Fraction(0),Fraction(1,2)]
    matches=[c for c in constants if abs(float(c)-float(v))<1e-12]
    assert len(matches)==1
    return matches[0]

def patterns(nu):
    # compressed k <= 9, capped gap <= 2; >= 9 original possible only with
    # at least one expandable gap (or compressed k already >= 9).
    for k in range(2,10):
        for r,g,b in itertools.product(range(k), repeat=3):
            if b==k-1 or (nu and g==k-1): continue
            # No inner vertex may miss both other heavy atoms. The exact
            # ordered adjacency formulas force b <= g <= r <= b+1.
            if not b<=g<=r<=b+1: continue
            anchors=sorted({0,k-1,r,g,b})
            gaps=[y-x for x,y in zip(anchors,anchors[1:])]
            if max(gaps)>2 or (k<9 and max(gaps)<2): continue
            yield k,(r,g,b),set(anchors)

def data(k,h,anchors,mu,nu):
    R=list(range(k)); G=list(range(k,2*k)); B=list(range(2*k,3*k-1))
    if nu: G=G[:-1]
    groups=[R,G,B]; inner=sum(groups,[])
    names=inner+list('abcuvwx')+([] if mu else ['y'])
    n=len(names); ix={v:i for i,v in enumerate(names)}
    def vset(xs):return frozenset(x for x in xs if x in ix)
    def vec(xs):
        a=np.zeros(n)
        for x in vset(xs):a[ix[x]]=1
        return a
    def adj(a,b):
        if isinstance(a,int) and isinstance(b,int):return k<=(a-b)%(3*k-1)<=2*k-1
        if isinstance(a,int):return adj(b,a)
        if isinstance(b,int):return a in 'abcuvw' and 'abcuvw'.index(a)%3==b//k
        if 'x' in [a,b]:return (b if a=='x' else a) in 'abcy'
        if 'y' in [a,b]:return (b if a=='y' else a) in 'uvwx'
        return (a in 'abc' and b in 'uvw' and 'abc'.index(a)!='uvw'.index(b)) or (b in 'abc' and a in 'uvw' and 'abc'.index(b)!='uvw'.index(a))
    N={a:vset(b for b in names if adj(a,b)) for a in names}
    pairs=[vset([a,b]) for a,b in zip('abc','uvw')]
    heavy=[h[i]+i*k for i in range(3)]
    H=vset(heavy)
    # Exact cliques from all original r/b boundary representatives, marked g,
    # and any whole-color with another missing-color opposite hex pair.
    L=[(N[a],a//k if isinstance(a,int) else None) for a in names
       if not isinstance(a,int) or a//k!=1 or a%k in anchors]
    for i in range(3):
        for j in range(3):
            if i!=j:L.append((pairs[i]|vset(groups[j]),i))
    L.append((vset('abcy'),None)); L.append((vset('uvwx'),None))
    # Exact inequalities from all known high-overlap mixed pairs.
    # For a clique indexed by missing color i containing the heavy atom
    # of another color j, the switch proof gives high intersection with each
    # outer neighborhood of color j (top and bottom).
    Aub=[];bub=[]
    def le(a,b):Aub.append(a);bub.append(b)
    for a in names:le(-vec(N[a]),-1/3)
    for c in groups:le(vec(c),TAU)
    for a in 'abcuvw':le(vec([a]),TAU)
    z=vec('xy');le(z,ZMAX)
    for j in range(3):
        res=vec(groups[j])-vec([heavy[j]])
        le(-vec([heavy[j]])-z,-(1/3-2*TAU))
        for side in ('abc','uvw'):
            other=[side[i] for i in range(3) if i!=j]
            le(res+vec(other),2*TAU)
        le(vec(groups[j])-2*vec([heavy[j]]),0)
    for l,i in L:
        le(vec(l),.5)
        if i is not None:
            for j in range(3):
                if heavy[j] in l and i!=j:
                    for a in 'abc'[j]+'uvw'[j]:le(vec(l|N[a]),.5)
    # If two exact independent sets share two heavy atoms, their overlap is
    # > tau, so no-good forces their union < 1/2.
    LL=sorted(set(l for l,i in L),key=lambda l:tuple(sorted(ix[v] for v in l))); pp=[]
    for i,l in enumerate(LL):
        for o in LL[i+1:]:
            c=l&o
            if len(c&H)>=2:le(vec(l|o),.5)
            elif c:pp.append((vec(c),vec(l|o)))
    return names,np.array(Aub),np.array(bub),pp

def solve(k,h,anchors,mu,nu,full=False):
    names,A,b,pp=data(k,h,anchors,mu,nu);n=len(names)
    res=linprog(np.zeros(n),A_ub=A,b_ub=b,A_eq=np.ones((1,n)),b_eq=[1],bounds=(0,None),method='highs')
    if res.status!=0 or not full:return res.status,res.x,names,len(pp)
    d=n+len(pp); M=lil_matrix((1+len(b)+2*len(pp),d));M[0,:n]=1;M[1:1+len(b),:n]=A
    lb=np.r_[1,np.full(len(b)+2*len(pp),-np.inf)];ub=np.r_[1,b,np.zeros(2*len(pp))]
    for i,(c,u) in enumerate(pp):
        r=1+len(b)+2*i;M[r,:n]=c;M[r,n+i]=-1;ub[r]=TAU
        M[r+1,:n]=u;M[r+1,n+i]=1;ub[r+1]=1.5
    rr=milp(np.zeros(d),integrality=np.r_[np.zeros(n),np.ones(len(pp))],bounds=Bounds(np.zeros(d),np.ones(d)),constraints=LinearConstraint(M.tocsr(),lb,ub),options={'time_limit':5})
    return rr.status,None if rr.x is None else rr.x[:n],names,len(pp)

def farkas(A,b):
    """Exact certificate for A*x <= b, x>=0, sum(x)=1.

    Find nonnegative rational y and rational z with y*A+z>=0 and
    y*b+z<0. Floating LP only proposes multipliers; every certificate is
    checked with exact Fraction arithmetic.
    """
    m,n=A.shape
    dual=linprog(np.r_[b,1.],A_ub=np.vstack([np.c_[-A.T,-np.ones(n)], [1.]*m+[0.]]),
        b_ub=np.r_[np.zeros(n),1.],bounds=[(0,None)]*m+[(None,None)],method='highs')
    if not dual.success or dual.fun>=-1e-9:raise RuntimeError('no dual certificate')
    y=[Fraction(float(v)).limit_denominator(10**6) for v in dual.x[:-1]]
    assert all(v>=0 for v in y)
    # Select the least z that makes every coordinate nonnegative. This also
    # absorbs tiny rationalization residuals without relying on tolerances.
    coef=[sum(y[i]*int(A[i,j]) for i in range(m) if y[i]) for j in range(n)]
    z=-min(coef)
    rhs=sum(y[i]*exact_rhs(b[i]) for i in range(m) if y[i])+z
    assert all(c+z>=0 for c in coef) and rhs<0
    return {'y':[[i,str(v)] for i,v in enumerate(y) if v], 'z':str(z), 'rhs':str(rhs)}

def check_farkas(A,b,c):
    m,n=A.shape; y={i:Fraction(v) for i,v in c['y']};z=Fraction(c['z'])
    assert all(0<=i<m and v>=0 for i,v in y.items())
    assert np.all(A == A.astype(int))
    assert len(y)==len(c['y'])
    coef=[sum(v*int(A[i,j]) for i,v in y.items())+z for j in range(n)]
    rhs=sum(v*exact_rhs(b[i]) for i,v in y.items())+z
    assert all(v>=0 for v in coef) and rhs==Fraction(c['rhs']) and rhs<0

def main():
    p=argparse.ArgumentParser();p.add_argument('--full',action='store_true');p.add_argument('--limit',type=int,default=0);p.add_argument('--certificates',action='store_true');p.add_argument('--verify');a=p.parse_args()
    if a.verify:
        certs=json.load(open(a.verify));wanted={(mu,nu,k,tuple(h)) for mu,nu in itertools.product(range(2),repeat=2) for k,h,_ in patterns(nu)}
        seen=set()
        for c in certs:
            mu,nu,k,h=c['mu'],c['nu'],c['k'],tuple(c['h']);key=(mu,nu,k,h);assert key not in seen;seen.add(key)
            names,A,b,pp=data(k,h,set(h)|{0,k-1},mu,nu);check_farkas(A,b,c)
        assert seen==wanted
        print('Exact rational replay:',len(seen),'of',len(wanted),'patterns infeasible');return
    counts={};tested=0;certs=[]
    for mu,nu in itertools.product(range(2), repeat=2):
        for k,h,anchors in patterns(nu):
            st,x,names,pairs=solve(k,h,anchors,mu,nu,a.full); tested+=1
            counts[(mu,nu,st)]=counts.get((mu,nu,st),0)+1
            if a.certificates and st==2:
                names,A,b,pp=data(k,h,anchors,mu,nu)
                certs.append(dict(mu=mu,nu=nu,k=k,h=h,**farkas(A,b)))
            if st!=2:
                print('NONINFEASIBLE',mu,nu,k,h,sorted(anchors),st,pairs,dict(zip(names,x)) if x is not None else None,flush=True)
            if a.limit and tested>=a.limit:break
        if a.limit and tested>=a.limit:break
    if a.certificates:print(json.dumps(certs,separators=(',',':')))
    else:print('TESTED',tested,'COUNTS',counts,flush=True)

if __name__=='__main__':main()
