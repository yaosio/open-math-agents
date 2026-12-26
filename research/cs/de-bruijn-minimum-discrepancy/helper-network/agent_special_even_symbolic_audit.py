"""Independent case/trace and interval-expression audit of even K square.

No unbounded search and no replay of all 288 SMT queries. The local SMT
expressions are parsed as arithmetic data for deterministic finite controls.
"""
from collections import Counter
from itertools import product
from random import Random
import re
from agent_even_square_symbolic import build,zterms,mandatory,check,smt,L,M,Q,H,ELL
from agent_even_square_symbolic_fast import zfast

def ast(s):
    tok=iter(re.findall(r'\(|\)|[^\s()]+',s))
    def one(t):
        if t!='(':return int(t)if t.lstrip('-').isdigit() else t
        x=[]
        for u in tok:
            if u==')':return x
            x.append(one(u))
        raise ValueError(s)
    a=one(next(tok));assert next(tok,None) is None
    return a

def evaluate(X,env):
    if isinstance(X,int):return X
    if isinstance(X,str):return env[X]
    op,*ys=X
    if op=='ite':return evaluate(ys[1]if evaluate(ys[0],env)else ys[2],env)
    v=[evaluate(y,env)for y in ys]
    if op=='+':return sum(v)
    if op=='-':return -v[0]if len(v)==1 else v[0]-sum(v[1:])
    if op=='*':
        r=1
        for x in v:r*=x
        return r
    if op=='mod':return v[0]%v[1]
    if op=='=':return v[0]==v[1]
    if op in ('CA','CC'):
        m,L0,U0,s,h,l=v;k=2*m
        # Independent brute summation with modular membership, not the
        # min/max intersection or the three lifted interval formula.
        return sum(((-1)**(u-L0)if op=='CA'else 1)for u in range(L0,U0)if (u+s-h)%k<l)
    if op=='IN':
        m,x,h,l=v;return int((x-h)%(2*m)<l)
    raise ValueError(op)

def lin(X,m,q=0,h=0,l=0):return sum(x*y for x,y in zip(X,(m,q,h,l,1)))

def F(w,k):return w[1:]+((w[0]+1)%k,)
def orbit(w,k):
    s=w;out=[w];s=F(s,k)
    while s!=w:out.append(s);s=F(s,k)
    return out

def table(m):
    # Independent transcription, no call to the producer table.
    K=2*m;S={}
    for q in range(K):
        if q==0:s='1010'
        elif q==1:s='1101'if m%2 else '1100'
        elif q<=m-3:s='1000'
        elif q==m-2:s='1001'
        elif q==m-1:s='1010'if m%2 else '1011'
        elif m%2 and q==2*m-2:s='0100'
        else:s='0001'
        S[q]=tuple(map(int,s))
    return S

def concrete(m,seed):
    k=2*m;a=k-5;beta=m-2;C=k-2;R=Random(seed)
    # Vary donor and other letters' locations, including before first
    # donor, between donors, and after second donor.
    T=list(range(1,a+1))+[beta,beta]+[R.randrange(1,a+1)for _ in range(5)]
    R.shuffle(T);N=len(T)+2;i,j=[p+2 for p,x in enumerate(T)if x==beta][:2]
    V=[]
    for t in range(4):
        W=[a+1,0]+T[:]
        if t&2:W[i]=C
        if t&1:W[j]=0
        V.append(orbit(tuple(W),k))
    assert all(len(v)==k*N for v in V)
    assert len(set().union(*map(set,V)))==4*k*N
    p={s:F(s,k)for v in V for s in v}
    S=table(m)
    for q in range(k):
        for v in (0,1):
            if S[q][v]:
                x,y=V[v][q*N+i],V[v+2][q*N+i]
                assert x[1:]==y[1:]
                p[x],p[y]=p[y],p[x]
        for u in (0,1):
            if S[q][u+2]:
                x,y=V[2*u][q*N+j],V[2*u+1][q*N+j]
                assert x[1:]==y[1:]
                p[x],p[y]=p[y],p[x]
    Z={};w=V[0][0];z=(1,)*k
    while w not in Z:
        Z[w]=z;x=p[w];assert w[1:]==x[:-1]
        z=tuple(v+int(h==(w[0]+1)%k)-int(h==x[-1])for h,v in enumerate(z))
        w=x
    assert w==V[0][0] and z==(1,)*k and len(Z)==4*k*N
    return V,Z,i,j

def mandatory_options(m,t,b,q):
    # independent expansion to actual finite set options; only the
    # necessary selected letters are counted, no unknown positions.
    k=2*m;a=k-5;beta=m-2
    raw=[a+1,0,k-2 if t&2 else beta,0 if t&1 else beta,beta]+[h for h in range(1,a+1)if h!=beta]
    assert len(raw)==k-1
    if b:
        patterns=[(q,[(1,),(1,),(1,),(0,),(0,)]+[(0,1)]*(len(raw)-5))]
    else:
        patterns=[(q,[(0,)]*len(raw)),(q,[(1,)]+[(0,)]*(len(raw)-1)),
                  (q,[(1,),(1,),(0,),(0,),(0,)]+[(0,1)]*(len(raw)-5)),
                  (q-1,[(1,),(1,),(1,),(1,),(0,1)]+[(0,1)]*(len(raw)-5))]
    return [[{(a+d+x)%k for d in opts}for a,opts in zip(raw,shifts)]for x,shifts in patterns]

def audit(m):
    k=2*m;odd=m%2;cases,close=build(odd)
    V,Z,i,j=concrete(m,313+m);N=len(V[0])//k
    expected={}
    for q,t,b in product(range(k),range(4),(0,1)):
        expected[q,t,b]=Z[V[t][q*N+(i if not b else j)]]
    keys=set();expr_checks=0;option_checks=0
    for r,ix,off,t,b,lo,hi,D in cases:
        dlo,dhi=lin(lo,m),lin(hi,m)
        qpar=(lo[0]*odd+lo[-1]+off)%2
        slow=ast(zterms(D,H,ELL));fast=ast(zfast(D,H,ELL,odd,qpar))
        ml=[ast(x)for x in mandatory(t,b,H,ELL)]
        mu=[ast(x)for x in mandatory(t,b,H,L(c=1),True)]
        for q in range(dlo,dhi):
            if (q-dlo)%2!=off:continue
            assert (q,t,b)not in keys;keys.add((q,t,b))
            z=expected[q,t,b]
            # Direct exact transfer summation for every coordinate.
            w=[1]*k
            for (L0,U0,s0),sgn in D.items():
                low,up,shift=lin(L0,m,q),lin(U0,m,q),lin(s0,m,q)
                for u in range(low,up):w[(u+shift)%k]+=sgn*(-1)**(u-low)
            assert tuple(w)==z
            O=mandatory_options(m,t,b,q)
            # all singletons and deliberately wrapping/non-wrapping
            # intervals, checked against both arithmetic expressions.
            for h in range(k):
                env={'m':m,'q':q,'h':h,'l':1}
                delta=z[h]-1
                assert evaluate(slow,env)==evaluate(fast,env)==delta
                assert [evaluate(v,env)for v in mu]==[sum(h in ds for ds in opts)for opts in O]
                expr_checks+=1;option_checks+=len(O)
                for l in set((2,k-2,k//2)):
                    env['l']=l;I={(h+d)%k for d in range(l)}
                    delta=sum(z[a]-1 for a in I)
                    assert evaluate(slow,env)==evaluate(fast,env)==delta
                    assert [evaluate(v,env)for v in ml]==[sum(ds<=I for ds in opts)for opts in O]
                    expr_checks+=1;option_checks+=len(O)
    assert keys==set(expected)
    w=[0]*k
    for (L0,U0,s0),sgn in close.items():
        low,up,shift=lin(L0,m),lin(U0,m),lin(s0,m)
        for u in range(low,up):w[(u+shift)%k]+=sgn*(-1)**(u-low)
    assert w==[0]*k
    # All concrete unmarked phases must interpolate the appropriate
    # q-side segment. This also validates previous-translate wrap.
    beta=m-2
    positions=[0,1,i,j,next(p for p in range(j+1,N)if V[0][0][p]==beta)]
    positions += [next(p for p in range(2,N)if V[0][0][p]==a) for a in range(1,k-4)if a!=beta]
    assert len(positions)==len(set(positions))==k-1
    for q,t in product(range(k),range(4)):
        for p in range(N):
            if p==0 or p==1 or p<=i:
                e=expected[q,t,0];opt=mandatory_options(m,t,0,q)[min(p,2)]
            elif p<=j:e=expected[q,t,1];opt=mandatory_options(m,t,1,q)[0]
            else:
                Q0=(q+1)%k;e=expected[Q0,t,0];opt=mandatory_options(m,t,0,Q0)[3]
            W=V[t][q*N+p];assert Z[W]==e
            assert all(W[(s-p)%N]in choices for s,choices in zip(positions,opt))
    return k,N,i,j,len(keys),expr_checks,option_checks

def selected_smt():
    # Re-evaluate a few literal generated counterexample obligations,
    # including formerly unknown odd case34 via its exact simplification.
    for odd,idx in ((0,0),(0,16),(1,0),(1,34)):
        cases,_=build(odd)
        r,ix,off,t,b,lo,hi,D=cases[idx]
        cond=smt('and',smt('>=',M,6 if not odd else 7),smt('=',smt('mod',M,2),odd),
                 smt('<=',0,H),smt('<',H,L(m=2)),smt('<=',lo,Q),smt('<',Q,hi),
                 smt('=',smt('mod',smt('-',Q,lo),2),off))
        # Ensure domain isn't vacuous, no upper bound on m.
        assert check(cond)=='sat'
        p=(lo[0]*odd+lo[-1]+off)%2
        dl=zfast(D,H,ELL,odd,p)if (odd,idx)==(1,34)else zterms(D,H,ELL)
        bad=[smt('<',smt('+',dl,v),0)for v in mandatory(t,b,H,ELL)]
        ans=check(smt('and',cond,smt('<=',2,ELL),smt('<=',ELL,L(m=2,c=-2)),smt('or',*bad)))
        assert ans=='unsat',(odd,idx,ans)
        print('independent selected unbounded SMT replay',odd,idx,ans,flush=True)

if __name__=='__main__':
    for m in (6,7,8,9):print('concrete/formula/mandatory audit',audit(m),flush=True)
    selected_smt()
