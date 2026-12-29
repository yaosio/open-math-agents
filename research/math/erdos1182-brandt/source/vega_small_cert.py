"""Exact rational Farkas certificates for small Vega BASE graphs.
Each base represents arbitrary real blowup weights, not bounded graph order.
Branch only on violated independent-set-pair disjunctions. All leaves
must carry a verified rational infeasibility certificate.
"""
import numpy as np, itertools, json, time, argparse
from scipy.optimize import linprog
from fractions import Fraction
from pathlib import Path
TAU=Fraction(63,500); ALPHA=Fraction(99,200)

def bits(t):
    while t:
        b=t&-t;yield b.bit_length()-1;t-=b

def graph(k,mu,nu):
    names=list(range(3*k-1))+list('abcuvwx')+([] if mu else ['y'])
    if nu:names.remove(2*k-1)
    def adj(a,b):
        if isinstance(a,int) and isinstance(b,int):return k<=(a-b)%(3*k-1)<=2*k-1
        if isinstance(a,int):return adj(b,a)
        if isinstance(b,int):return a in 'abcuvw' and 'abcuvw'.index(a)%3==b//k
        if 'x' in [a,b]:return (b if a=='x' else a) in 'abcy'
        if 'y' in [a,b]:return (b if a=='y' else a) in 'uvwx'
        return (a in 'abc' and b in 'uvw' and 'abc'.index(a)!='uvw'.index(b)) or (b in 'abc' and a in 'uvw' and 'abc'.index(b)!='uvw'.index(a))
    E=[sum(1<<j for j,b in enumerate(names) if adj(a,b)) for a in names]
    return names,E

def maximal_ind_sets(E):
    q=len(E);allbits=(1<<q)-1;B=[allbits^(1<<i)^e for i,e in enumerate(E)];out=[]
    def bk(S,P,X):
        if not(P|X):out.append(S);return
        p=max(bits(P|X),key=lambda i:(P&B[i]).bit_count())
        for i in list(bits(P&~B[p])):
            b=1<<i;bk(S|b,P&B[i],X&B[i]);P&=~b;X|=b
    bk(0,allbits,0);return sorted(out)

def make_problem(k,mu,nu):
    names,E=graph(k,mu,nu);q=len(E);I=maximal_ind_sets(E)
    def row(mask,sgn=1):return tuple(sgn*int(mask>>i&1) for i in range(q))
    base=[(row(e,-1),-Fraction(1,3)) for e in E]+[(row(i),ALPHA) for i in I]
    # At most one outer/inner-color assumption exceptional. Use only the
    # raw universally necessary conditions here, no heavy-class reasoning.
    pairs=[]
    for A,B in itertools.combinations(I,2):
        inter=A&B;union=A|B
        if inter:pairs.append((inter,union))
    pairs=sorted(set(pairs));return names,E,I,base,pairs,row

def farkas(rows,q):
    A=np.array([a for a,b in rows],dtype=float);b=np.array([float(b) for a,b in rows])
    # nonnegative y, free t, A^T y+t>=0; b^T y+t<=-1
    D=np.vstack([np.c_[-A.T,-np.ones(q)],np.r_[b,1][None,:]])
    d=np.r_[np.zeros(q),-1]
    lp=linprog(np.r_[np.ones(len(rows)),0],A_ub=D,b_ub=d,bounds=[(0,None)]*len(rows)+[(None,None)],method='highs')
    if lp.status!=0:raise RuntimeError('no dual',lp.status)
    for den in [10**4,10**6,10**8,10**10]:
        y=[Fraction(max(0,round(v*den)),den) for v in lp.x[:-1]]
        t=max(-sum(z*a[i] for z,(a,b) in zip(y,rows)) for i in range(q))
        v=sum(z*b for z,(a,b) in zip(y,rows))+t
        if v<0:
            assert all(sum(z*a[i] for z,(a,b) in zip(y,rows))+t>=0 for i in range(q))
            return {'y':[[i,z.numerator,z.denominator] for i,z in enumerate(y) if z], 't':[t.numerator,t.denominator], 'gap':[v.numerator,v.denominator]}
    raise RuntimeError('Farkas rounding failed')

def solve(k,mu,nu,maxnodes,secs,save=True):
    names,E,I,base,pairs,row=make_problem(k,mu,nu);q=len(E);A0=np.array([r for r,b in base]);b0=np.array([float(b) for r,b in base])
    Pa=np.array([row(p[0]) for p in pairs]);Pb=np.array([row(p[1]) for p in pairs]);nodes=0;leaves=0;t=time.monotonic();cache={}
    complete=True;why=''
    def rec(choices):
        nonlocal nodes,leaves,complete,why
        if nodes>=maxnodes or time.monotonic()-t>secs:
            complete=False;why='cap';return None
        nodes+=1
        more=[(tuple(Pa[i]),TAU) if c==0 else (tuple(Pb[i]),Fraction(1,2)) for i,c in choices]
        rows=base+more
        A=np.array([r for r,b in rows],dtype=float);b=np.array([float(b) for r,b in rows])
        lp=linprog(np.zeros(q),A_ub=A,b_ub=b,A_eq=np.ones((1,q)),b_eq=[1],bounds=(0,None),method='highs')
        if lp.status==2:
            leaves+=1
            return {'cert':farkas(rows,q)} if save else {'cert':None}
        if lp.status!=0:complete=False;why='solver status '+str(lp.status);return None
        if not pairs:complete=False;why='feasible';return None
        av=Pa@lp.x-float(TAU);bv=Pb@lp.x-.5
        # max-min violation guarantees both sides violated (unless tolerance)
        score=np.minimum(av,bv)
        i=int(np.argmax(score))
        if score[i]<1e-8:
            complete=False;why='feasible relaxation '+str(dict(zip(names,lp.x.tolist())));return None
        left=rec(choices+[(i,0)])
        if not complete:return None
        right=rec(choices+[(i,1)])
        if not complete:return None
        return {'branch':i,'left':left,'right':right}
    tree=rec([])
    print('VEGA',k,mu,nu,'n',q,'maxinds',len(I),'pairs',len(pairs),'nodes',nodes,'leaves',leaves,'complete',complete,'time',round(time.monotonic()-t,3),'why',why,flush=True)
    if complete and save:
        p=Path(__file__).parent.parent/'certificates';p.mkdir(exist_ok=True)
        (p/f'vega-{k}-{mu}{nu}.json').write_text(json.dumps({'k':k,'mu':mu,'nu':nu,'tree':tree,'nodes':nodes,'leaves':leaves},separators=(',',':')))
    return complete

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--k',type=int,default=0);p.add_argument('--nodes',type=int,default=5000);p.add_argument('--secs',type=int,default=30);p.add_argument('--nocert',action='store_true');p.add_argument('--mu',type=int,default=-1);p.add_argument('--nu',type=int,default=-1);a=p.parse_args()
    for k in [a.k] if a.k else range(2,9):
        for mu,nu in itertools.product([0,1],repeat=2):
            if a.mu!=-1 and mu!=a.mu:continue
            if a.nu!=-1 and nu!=a.nu:continue
            solve(k,mu,nu,a.nodes,a.secs,not a.nocert)
