"""Rigorous scaled-integer log bounds and LP-dual upper certificates.
Solver is only a heuristic source of dual multipliers."""
from verify_certificate import *
from conflict_cap import build
from math import ceil
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np
from collections import defaultdict
SCALE=10**12

def log_upper(x):
    # x >=1, use 15 alternating terms; last positive => upper.
    y=x-1
    assert 0<=y<1
    return sum(((-1)**(i+1))*y**i/i for i in range(1,16))
def ceilq(x):return (x.numerator+x.denominator-1)//x.denominator
def log2_lower():
    return 2*sum(Q(1,3**(2*i+1)*(2*i+1)) for i in range(20))
def get_rows(t,groups):
    ps=[p for p in range(5,t) if isprime(p)]
    opts={p:options(p,t) for p in ps}
    # Only choose improving exact states. No state = relaxed baseline.
    vars=[(p,a) for p in ps for a in opts[p] if a]
    idx={v:i for i,v in enumerate(vars)}
    costs=[ceilq(SCALE*log_upper(opts[p][a]/opts[p][0])) for p,a in vars]
    rows=[]
    for p in ps:
        J=[idx[p,a] for a in opts[p] if a]
        if J:rows.append((J,[1]*len(J),1))
    prime_rows={p:i for i,(J,_,_) in enumerate(rows) for p in [vars[J[0]][0]]}
    # Independent clauses from exact incoming valuations. Any 1-, 2-,
    # or 3-source tuple with total incoming >= recipient exponent is forbidden.
    _,_,fs=build(t)
    sets=set()
    for f in fs:
        if all(v in idx for v in f):
            J=tuple(sorted(idx[v] for v in f))
            sets.add(J)
    for J in sorted(sets):rows.append((list(J),[1]*len(J),len(J)-1))
    # Aggregate conditional valuation inequalities. For receiver (q,b),
    # any subset of source primes has total charge <= M, or <= b-1
    # when q's exact state b is selected. Use capped source valuations.
    inc=defaultdict(list)
    for j,(p,a) in enumerate(vars):
        z=exponential_sum(p,a)
        for q in prime_rows:
            if p!=q and z%q==0:
                inc[q].append((j,valuation(z,q)))
    for q,L in sorted(inc.items()):
        for b in opts[q]:
            if b==0:continue
            sources=defaultdict(list)
            for j,v in L:sources[vars[j][0]].append((j,min(v,b)))
            ranked=sorted(sources,key=lambda p:max(costs[j]/v for j,v in sources[p]),reverse=True)
            for n in sorted(set([4,8,16,32,64,128,256,len(ranked)])):
                if n>len(ranked) or n==0:continue
                S=ranked[:n];M=sum(max(v for j,v in sources[p]) for p in S)
                if M<b:continue
                vals=[(j,v) for p in S for j,v in sources[p]]
                rows.append(([idx[q,b]]+[j for j,v in vals],[M-b+1]+[v for j,v in vals],M))
    # Tight integer co-bounds for each selected small group; exact enumeration.
    for G in groups:
        g=list(G)
        J=[idx[p,a] for p in g for a in opts[p] if a]
        if not J:continue
        W={vars[j]:costs[j] for j in J}
        charges={(p,a,q):valuation(exponential_sum(p,a),q) for p in g for a in opts[p] if a for q in g if p!=q}
        cap=0
        for st in product(*(opts[p] for p in g)):
            v=sum(W[p,a] for p,a in zip(g,st) if a)
            if v<=cap:continue
            if all(not b or sum(charges[p,a,q] for p,a in zip(g,st) if p!=q and a)<b for q,b in zip(g,st)):
                cap=v
        # Normalize coefficients to avoid numerical range trouble in LP only; exact rows stay integers
        rows.append((J,[costs[j] for j in J],cap))
    return ps,opts,vars,costs,rows,prime_rows

def run(t,paths,dst):
    groups=set()
    for p in paths:
        C=json.load(open(p))
        groups.update(tuple(sorted(g)) for g in C['groups'])
    ps,opts,vars,costs,rows,prime_rows=get_rows(t,sorted(groups))
    print('vars',len(vars),'constraints',len(rows),'groups',len(groups),flush=True)
    ri=[];ci=[];vals=[];rhs=[];scales=[]
    # All rows have nonnegative coefficients.
    for i,(J,V,b) in enumerate(rows):
        u=max(V);scales.append(u);rhs.append(b/u)
        ri.extend([i]*len(J));ci.extend(J);vals.extend(v/u for v in V)
    mat=coo_matrix((vals,(ri,ci)),shape=(len(rows),len(vars))).tocsc()
    r=linprog(-np.array(costs,dtype=float)/SCALE,A_ub=mat,b_ub=np.array(rhs),bounds=(0,None),method='highs')
    assert r.success
    print('LP log gain',-r.fun,flush=True)
    DEN=10**9
    # y in units scaled integer objective; original rows; round up.
    dual=[max(0,ceil(-float(y)*SCALE/u*DEN)) for y,u in zip(r.ineqlin.marginals,scales)]
    cover=[0]*len(vars)
    for y,(J,V,b) in zip(dual,rows):
        for j,v in zip(J,V):cover[j]+=v*y
    # Repair tiny numerical deficit by adding weight to each own prime row.
    for p,k in prime_rows.items():
        J,V,b=rows[k]
        z=max([0]+[DEN*costs[j]-cover[j] for j in J])
        if z:
            dual[k]+=z
            for j in J:cover[j]+=z
    assert all(v>=DEN*c for v,c in zip(cover,costs))
    objective=sum(y*b for y,(_,_,b) in zip(dual,rows))
    base=prod(opts[p][0] for p in ps)
    # Instead of gigantic exact log(base), sum individual upper bounds.
    baselog=Q(sum(ceilq(10**20*log_upper(opts[p][0])) for p in ps),10**20)
    baselog+=log_upper(Q(2*(t-1),2*(t-1)-1))+log_upper(1+Q(1,2**114))
    gain=Q(objective,DEN*SCALE)
    lamlog=log_upper(Q(t+1,t));target=log2_lower()
    A=int((target-baselog-gain)/lamlog)
    assert baselog+gain+lamlog*A<target
    print('EXACT LP bound',A,'total log upper',float(baselog+gain+lamlog*A),'dual nonzero',sum(y>0 for y in dual),flush=True)
    # Persist all data to audit; independent verifier reconstructs clauses and group bounds.
    json.dump({'cutoff':t,'groups':[list(g) for g in sorted(groups)],'dual_denom':DEN,'dual':[[i,y] for i,y in enumerate(dual) if y],'excluded_through':A},open(dst,'w'),indent=2)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[3:],sys.argv[2])
