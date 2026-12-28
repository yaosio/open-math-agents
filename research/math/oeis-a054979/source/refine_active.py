"""Resume from a checked dual's support, rather than solve a huge LP afresh.
Only live (nonzero dual) constraints and one-state rows are initially kept.
The prior dual certifies that the relaxed optimum cannot exceed the prior
certified bound, up to the negligible dual rounding. Add newly violated
aggregate and small forbidden-tuple inequalities as needed."""
from log_lp import *
from time import monotonic
from collections import defaultdict
from itertools import combinations
import gzip

def run(src,dst,rounds,cutoff=None):
 with (gzip.open(src,'rt') if src.endswith('.gz') else open(src)) as f:C=json.load(f)
 t=cutoff or C['cutoff'];assert t>=C['cutoff'] and t%2==0
 ps=[p for p in range(5,t) if isprime(p)]
 opts={p:options(p,t) for p in ps}
 vars=[(p,a) for p in ps for a in opts[p] if a];idx={v:j for j,v in enumerate(vars)}
 costs=[ceilq(SCALE*log_upper(opts[p][a]/opts[p][0])) for p,a in vars]
 rows=[];seen=set();prime_rows={}
 # Always retain choice constraints, retain all other prior certificate support.
 for p in ps:
    J=[idx[p,a] for a in opts[p] if a]
    if J:
        prime_rows[p]=len(rows);rows.append((J,[1]*len(J),1))
        seen.add((tuple(zip(J,[1]*len(J))),1))
 for R in C['rows']:
    v=tuple(sorted((idx[p,a],w) for p,a,w in R['terms']))
    K=(v,R['rhs'])
    if K not in seen:
        seen.add(K);rows.append(([j for j,w in v],[w for j,w in v],R['rhs']))
 inc=defaultdict(lambda:defaultdict(list))
 for j,(p,a) in enumerate(vars):
    z=exponential_sum(p,a)
    for q in prime_rows:
        if p!=q and z%q==0:inc[q][p].append((j,valuation(z,q)))
 baselog=Q(sum(ceilq(10**20*log_upper(opts[p][0])) for p in ps),10**20)
 baselog+=log_upper(Q(2*(t-1),2*(t-1)-1))+log_upper(1+Q(1,2**114))
 lamlog=log_upper(Q(t+1,t));target=log2_lower();DEN=10**9
 print('initial',len(vars),len(rows),flush=True)
 def add(J,V,b):
    K=(tuple(sorted(zip(J,V))),b)
    if K not in seen:
        seen.add(K);rows.append((J,V,b));return 1
    return 0
 for it in range(rounds+1):
    start=monotonic();ri=[];ci=[];vals=[];rhs=[];scales=[]
    for i,(J,V,b) in enumerate(rows):
        u=max(V);scales.append(u);rhs.append(b/u)
        ri.extend([i]*len(J));ci.extend(J);vals.extend(v/u for v in V)
    mat=coo_matrix((vals,(ri,ci)),shape=(len(rows),len(vars))).tocsc()
    r=linprog(-np.array(costs,dtype=float)/SCALE,A_ub=mat,b_ub=np.array(rhs),bounds=(0,None),method='highs')
    assert r.success
    dual=[max(0,ceil(-float(y)*SCALE/u*DEN)) for y,u in zip(r.ineqlin.marginals,scales)];cover=[0]*len(vars)
    for y,(J,V,b) in zip(dual,rows):
        for j,v in zip(J,V):cover[j]+=v*y
    for p,k in prime_rows.items():
        J,V,b=rows[k];z=max([0]+[DEN*costs[j]-cover[j] for j in J])
        dual[k]+=z
        for j in J:cover[j]+=z
    assert all(v>=DEN*c for v,c in zip(cover,costs))
    gain=Q(sum(y*b for y,(_,_,b) in zip(dual,rows)),DEN*SCALE)
    A=int((target-baselog-gain)/lamlog);assert baselog+gain+lamlog*A<target
    if A>=C['excluded_through']:
        out=[{'multiplier':y,'rhs':b,'terms':[[*vars[j],v] for j,v in zip(J,V)]} for y,(J,V,b) in zip(dual,rows) if y]
        tmp=dst+'.tmp'
        json.dump({'cutoff':t,'scale':SCALE,'dual_denom':DEN,'excluded_through':A,'rows':out},open(tmp,'w'),separators=(',',':'))
        import os
        os.replace(tmp,dst)
    print(f'Round {it} gain {-r.fun:.12f} exact bound {A}, rows {len(rows)}, seconds {monotonic()-start:.2f}',flush=True)
    if it==rounds:break
    new=0;xx=r.x
    for q,S in inc.items():
        for b in opts[q]:
            if not b:continue
            j0=idx[q,b];x0=xx[j0]
            if x0<=1e-10:continue
            M=0;L=[];score=-(b-1)*x0
            # Generate aggregate; exact validity checker handles all caps.
            for p,terms in S.items():
                val,m=max((sum(min(v,m)*xx[j] for j,v in terms)-m*(1-x0),m) for m in range(1,b+1))
                if val>1e-10:
                    M+=m;L.extend((j,min(v,m)) for j,v in terms);score+=val
            if score>1e-8 and M>=b:
                K=[(j0,M-b+1)]+L
                new+=add([j for j,v in K],[v for j,v in K],M)
            # Strongest pair and triple clauses that are violated.
            L2=[(j,v,vars[j][0]) for p,terms in S.items() for j,v in terms if xx[j]+x0>1+1e-9]
            for j,v,p in L2:
                if v>=b:new+=add([j0,j],[1,1],1)
            # Any violated triple requires each source x > 1-x0.
            # Keep top candidates by incoming weight, enough to identify a
            # strong cut per receiver (not an exhaustive separation).
            byv=defaultdict(list)
            for j,v,p in L2:
                if v<b:byv[v].append((xx[j],j,p))
            tops=[(x,j,p,v) for v,Lv in byv.items() for x,j,p in sorted(Lv,reverse=True)[:8]]
            for (x,j,p,v),(y,k,s,w) in combinations(tops,2):
                if p!=s and v+w>=b and x+y+x0>2+1e-9:
                    new+=add([j0,j,k],[1,1,1],2)
    print('violated cuts',new,flush=True)
    if not new:break
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]) if len(sys.argv)>4 else None)
