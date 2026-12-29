"""Exact SAT on the symmetric reformulation of Francis's {2},{1,2},{2,5}; k=9.
Only the case of endpoints in distinct swap pairs (0,2) is tested.
A found witness is independently replayed with bitsets. UNSAT is bounded only.
"""
import argparse,json,time,pathlib
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def encode(n, packed, cuts=False, dag=False, lazy=False, hybrid=False):
    assert n%2==0 and n>=4
    p=IDPool()
    clauses=[];products=[]
    def add(*x):clauses.append(list(x))
    def mat(name,inv=False):
        return [[p.id((name,i & ~1 if inv else i,j ^ (i&1) if inv else j))
                 for j in range(n)] for i in range(n)]
    def same(a,b):
        if a!=b:add(-a,b);add(a,-b)
    def invariance(A):
        for i in range(0,n,2):
            for j in range(n):same(A[i][j],A[i^1][j^1])
    def product(A,B,C,prefix,skip=False,mask=None,steps=(1,1)):
        for i in range(0,n,2 if skip else 1):
            for j in range(n):
                terms=[(A[i][h],B[h][j]) for h in range(n)
                       if not dag or (h//2-i//2>=steps[0] and j//2-h//2>=steps[1])]
                if lazy:
                    products.append((C[i][j],mask[i][j] if mask is not None else None,terms))
                    if hybrid:
                        for a,b in terms:add(-a,-b,C[i][j])
                        if mask is not None:add(-mask[i][j],C[i][j])
                    continue
                ww=[]
                if mask is not None:ww.append(mask[i][j])
                for h in range(n):
                    if dag and (h//2-i//2<steps[0] or j//2-h//2<steps[1]):continue
                    a,b=A[i][h],B[h][j]
                    w=p.id((prefix,i,j,h))
                    ww.append(w)
                    add(-w,a);add(-w,b);add(-a,-b,w)
                    add(-w,C[i][j])
                if mask is not None:add(-mask[i][j],C[i][j])
                add(-C[i][j],*ww)
    R=mat('R');end=n-2 if dag else 2
    H=mat('H',packed);K=mat('K',packed);T=mat('T',packed)
    if dag:
        for A,minstep in [(R,1),(H,2),(K,4),(T,2)]:
            for i in range(n):
                for j in range(n):
                    if j//2-i//2<minstep:add(-A[i][j])
    product(R,R,H,'RR') # both halves must obey the shared result
    if not packed:invariance(H)
    # R union H must be invariant; H already invariant
    for i in range(0,n,2):
        for j in range(n):
            add(H[i][j],-R[i][j],R[i^1][j^1])
            add(H[i][j],R[i][j],-R[i^1][j^1])
    product(H,H,K,'HH',skip=packed,steps=(2,2))
    if not packed:invariance(K)
    product(R,K,T,'RHH',mask=H,steps=(1,4))
    if not packed:invariance(T)
    # Positive path length 9 from 0 to 2. Exactly one position at each time.
    k=9
    P=[[p.id(('P',t,i)) for i in range(n)] for t in range(k+1)]
    for row in P:
        clauses.extend(CardEnc.equals(row,1,vpool=p,encoding=1).clauses)
    add(P[0][0]);add(P[k][end])
    if dag:
        for t in range(k+1):
            for i in range(n):
                if i//2<t or end//2-i//2<k-t:add(-P[t][i])
    for t in range(k):
        for i in range(n):
            for j in range(n):
                add(-P[t][i],-P[t+1][j],R[i][j])
    # Negative path 1 to 3, exact length 9: overapproximate forward reachability.
    D=[[p.id(('D',t,i)) for i in range(n)] for t in range(k+1)]
    add(D[0][1]);add(-D[k][end^1])
    for t in range(k):
        for i in range(n):
            for j in range(n):
                add(-D[t][i],-R[i][j],D[t+1][j])
    if cuts:
        # Exact shared-H reachability rows/columns for the forced masks.
        def reach(start, reverse=False):
            prefix = 'back' if reverse else 'front'
            A=[[p.id((prefix,l,i)) for i in range(n)] for l in range(6)]
            for i in range(n):add(A[0][i] if i==start else -A[0][i])
            for l in range(1,6):
                for i in range(n):
                    terms=[]
                    for j in range(n):
                        a,b=A[l-1][j],H[i][j] if reverse else H[j][i]
                        w=p.id((prefix,l,i,j,'w'))
                        add(-w,a);add(-w,b);add(-a,-b,w);add(-w,A[l][i]);terms.append(w)
                    add(-A[l][i],*terms)
            return A
        front=reach(0);back=reach(end,True)
        for l in range(1,10,2):
            t=(l-1)//2
            for i in range(n):
                # Any R-positive odd prefix cannot have a G path, as the
                # even suffix can be replayed through the shared square H.
                add(-P[l][i],-D[l][i^1])
                add(-P[l][i],front[t+1][i])
                if t>=2:add(-P[l][i],front[t-1][i])
                # Likewise each odd suffix beginning at an even position.
                add(-P[9-l][i],back[t+1][i])
                if t>=2:add(-P[9-l][i],back[t-1][i])
        for l in range(0,10,2):
            for i in range(n):add(-P[l][i],D[l][i^1])
        # Every odd segment starting at an even position has absent G^len:
        # both surrounding sections have even length and share H powers.
        # Views {1,2}, {2,5}, multiplied by H as needed, require masks.
        for a in range(0,10,2):
            for b in range(a+1,10,2):
                l=b-a
                if l not in (1,3,5,7):continue
                A=H if l in (1,5) else K
                for i in range(n):
                    for j in range(n):
                        add(-P[a][i],-P[b][j],A[i][j])
                        if l==1:add(-P[a][i],-P[b][j],-R[i^1][j^1])
    return p,clauses,R,products

def verify(R,dag=False):
    n=len(R); E=[sum(int(v)<<j for j,v in enumerate(row)) for row in R]
    def prod(A,B):
        out=[]
        for row in A:
            x=0
            for j in range(n):
                if row>>j&1:x|=B[j]
            out.append(x)
        return out
    P={1:E}
    for l in range(2,10):P[l]=prod(P[l-1],E)
    for S in [(2,),(1,2),(2,5)]:
        for i in range(n):
            for j in range(n):
                assert any(P[l][i]>>j&1 for l in S)==any(P[l][i^1]>>(j^1)&1 for l in S)
    end=n-2 if dag else 2
    assert P[9][0]>>end&1 and not P[9][1]>>(end^1)&1

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('n',type=int);ap.add_argument('--baseline',action='store_true');ap.add_argument('--budget',type=int,default=100000);ap.add_argument('--cuts',action='store_true');ap.add_argument('--dag',action='store_true');ap.add_argument('--lazy',action='store_true');ap.add_argument('--hybrid',action='store_true')
    a=ap.parse_args();t=time.monotonic()
    p,cs,R,products=encode(a.n,not a.baseline,a.cuts,a.dag,a.lazy or a.hybrid,a.hybrid);build=time.monotonic()-t
    print('n',a.n,'packed',not a.baseline,'cuts',a.cuts,'dag',a.dag,'lazy',a.lazy,'hybrid',a.hybrid,'variables',p.top,'clauses',len(cs),'build',build,flush=True)
    with Solver(name='g42',bootstrap_with=cs) as s:
        t=time.monotonic();rounds=0;added=0
        while True:
            left=a.budget-s.accum_stats().get('conflicts',0)
            if left<=0:sat=None;break
            s.conf_budget(left);sat=s.solve_limited()
            if sat is not True or not products:break
            model=set(s.get_model());bad=[]
            for c,mask,terms in products:
                present=mask is not None and mask in model
                if not present:
                    witness=next(((x,y) for x,y in terms if x in model and y in model),None)
                    present=witness is not None
                else:witness=None
                if present and c not in model:
                    bad.append([-mask,c] if witness is None else [-witness[0],-witness[1],c])
                elif not present and c in model:
                    # Each AND has at least one currently false input; every
                    # genuine satisfying witness must flip one selected input.
                    if a.hybrid:
                        ws=[]
                        for x,y in terms:
                            w=p.id(('lazyw',c,x,y));ws.append(w)
                            bad.extend([[-w,x],[-w,y],[-x,-y,w]])
                        bad.append([-c]+([mask] if mask is not None else [])+ws)
                    else:
                        clause=[-c]+([mask] if mask is not None else [])+[x if x not in model else y for x,y in terms]
                        bad.append(list(dict.fromkeys(clause)))
            if not bad:break
            for cl in bad:s.add_clause(cl)
            rounds+=1;added+=len(bad)
            if rounds>=2000:sat=None;break
        elapsed=time.monotonic()-t
        if products: print('lazy rounds',rounds,'added',added,flush=True)
        print('result',sat,'seconds',elapsed,'stats',s.accum_stats(),flush=True)
        if sat is True:
            model=set(s.get_model());M=[[v in model for v in row] for row in R];verify(M,a.dag)
            f=pathlib.Path(__file__).parent.parent/('francis9-swap-'+str(a.n)+('-dag' if a.dag else '')+'.json')
            f.write_text(json.dumps(M));print('independent replay PASS',f)
