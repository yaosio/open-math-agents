"""Optimize aggregate constraints by separating the current fractional LP solution.
Every emitted row is verified by verify_log_dual.py, not by this solver."""
from log_lp_agg import *
from time import monotonic

def run(t,paths,dst,rounds=8):
 groups=set()
 for p in paths:groups.update(tuple(sorted(g)) for g in json.load(open(p))['groups'])
 ps,opts,vars,costs,rows,prime_rows=get_rows(t,sorted(groups))
 idx={v:j for j,v in enumerate(vars)}
 inc=defaultdict(lambda:defaultdict(list))
 for j,(p,a) in enumerate(vars):
    z=exponential_sum(p,a)
    for q in prime_rows:
        if p!=q and z%q==0:inc[q][p].append((j,valuation(z,q)))
 print('initial',len(vars),len(rows),flush=True)
 seen=set()
 DEN=10**9
 for it in range(rounds+1):
    start=monotonic();ri=[];ci=[];vals=[];rhs=[];scales=[]
    for i,(J,V,b) in enumerate(rows):
        u=max(V);scales.append(u);rhs.append(b/u)
        ri.extend([i]*len(J));ci.extend(J);vals.extend(v/u for v in V)
    mat=coo_matrix((vals,(ri,ci)),shape=(len(rows),len(vars))).tocsc()
    r=linprog(-np.array(costs,dtype=float)/SCALE,A_ub=mat,b_ub=np.array(rhs),bounds=(0,None),method='highs')
    assert r.success
    dual=[max(0,ceil(-float(y)*SCALE/u*DEN)) for y,u in zip(r.ineqlin.marginals,scales)]
    cover=[0]*len(vars)
    for y,(J,V,b) in zip(dual,rows):
        for j,v in zip(J,V):cover[j]+=v*y
    for p,k in prime_rows.items():
        J,V,b=rows[k];z=max([0]+[DEN*costs[j]-cover[j] for j in J])
        if z:
            dual[k]+=z
            for j in J:cover[j]+=z
    assert all(v>=DEN*c for v,c in zip(cover,costs))
    objective=sum(y*b for y,(_,_,b) in zip(dual,rows))
    baselog=Q(sum(ceilq(10**20*log_upper(opts[p][0])) for p in ps),10**20)
    baselog+=log_upper(Q(2*(t-1),2*(t-1)-1))+log_upper(1+Q(1,2**114))
    gain=Q(objective,DEN*SCALE);lamlog=log_upper(Q(t+1,t));target=log2_lower()
    A=int((target-baselog-gain)/lamlog)
    if A>=231:
        assert baselog+gain+lamlog*A<target
        out=[{'multiplier':y,'rhs':b,'terms':[[*vars[j],v] for j,v in zip(J,V)]} for y,(J,V,b) in zip(dual,rows) if y]
        json.dump({'cutoff':t,'scale':SCALE,'dual_denom':DEN,'excluded_through':A,'rows':out},open(dst,'w'),separators=(',',':'))
    print(f'Round {it} gain {-r.fun:.12f} exact bound {A}, rows {len(rows)}, seconds {monotonic()-start:.2f}',flush=True)
    if it==rounds:break
    new=[];xx=r.x
    for q,S in inc.items():
        for b in opts[q]:
            if not b:continue
            j0=idx[q,b];x0=xx[j0]
            if x0<=1e-10 or x0>=1-1e-10:continue
            M=0;L=[];score=-(b-1)*x0
            for p,terms in S.items():
                candidates=[(sum(min(v,m)*xx[j] for j,v in terms)-m*(1-x0),m) for m in range(1,b+1)]
                val,m=max(candidates)
                if val>1e-10:
                    M+=m
                    L.extend((j,min(v,m)) for j,v in terms)
                    score+=val
            if score>1e-8 and M>=b:
                K=tuple(sorted([(j0,M-b+1)]+L))
                if K not in seen:
                    seen.add(K);new.append(([j for j,v in K],[v for j,v in K],M))
    print('violated aggregate cuts',len(new),flush=True)
    if not new:break
    rows+=new
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[4:],sys.argv[2],int(sys.argv[3]))
