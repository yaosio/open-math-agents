"""Exact parity/twin reduction for complementary nonsingular binary principal minors.
A two-twin Schur complement removes pairs from the same color without changing the residual matrix.
"""
from collections import Counter
import random,time

def rank(rows,mask):
    piv={}
    for i,a in enumerate(rows):
        if not mask>>i&1:continue
        x=a&mask
        while x:
            j=x.bit_length()-1
            if j in piv:x^=piv[j]
            else:piv[j]=x;break
    return len(piv)

def feasible(rows,mask=None):
    if mask is None:mask=(1<<len(rows))-1
    if mask==0:return 0
    if rank(rows,mask)*2<mask.bit_count():return None
    first=mask&-mask; sub=mask
    while sub:
        if sub&first and rank(rows,sub)==sub.bit_count() and rank(rows,mask^sub)==(mask^sub).bit_count():return sub
        sub=(sub-1)&mask
    return None

def compress(rows):
    n=len(rows);mask=(1<<n)-1;history=[];forced=[]
    while True:
        if rank(rows,mask)*2<mask.bit_count():return None,history,forced,'rank'
        vs=[i for i in range(n) if mask>>i&1]
        if any(not rows[i]&mask for i in vs):return None,history,forced,'zero'
        cls=[]
        while vs:
            u=vs.pop(0);t=[u]
            for v in vs[:]:
                if ((rows[u]>>u)&1)==((rows[v]>>v)&1) and not ((rows[u]^rows[v])&mask&~((1<<u)|(1<<v))):t.append(v);vs.remove(v)
            if len(t)>1:cls.append(t)
        forced=[];changed=False
        for t in cls:
            d=rows[t[0]]>>t[0]&1;a=rows[t[0]]>>t[1]&1
            if d==a:
                if len(t)>2:return None,history,forced,'identical'
                forced.append(tuple(t))
            elif len(t)>2:
                keep=1 if len(t)%2 else 2; drop=t[keep:];history.append((tuple(t[:keep]),tuple(drop)))
                for v in drop:mask^=1<<v
                changed=True
        if not changed:return mask,history,forced,'ok'

def solve(rows):
    mask,hist,forced,reason=compress(rows)
    if mask is None:return None,reason,0,len(hist)
    if not mask:return 0,reason,0,len(hist)
    first=mask&-mask;sub=mask;tests=0
    while sub:
        if sub&first and all((sub>>a&1)!=(sub>>b&1) for a,b in forced):
            tests+=1
            if rank(rows,sub)==sub.bit_count() and rank(rows,mask^sub)==(mask^sub).bit_count():
                # All removed pairs assigned to complement; pair deletion is reversible.
                assert rank(rows,sub)==sub.bit_count() and rank(rows,((1<<len(rows))-1)^sub)==len(rows)-sub.bit_count()
                return sub,reason,tests,len(hist)
        sub=(sub-1)&mask
    return None,reason,tests,len(hist)

def test():
    rng=random.Random(544);count=Counter();t=time.monotonic()
    for n in range(1,11):
        for k in range(500):
            # Random quotient inflated by equal-neighborhood classes, all four internal types.
            m=rng.randrange(1,n+1);cl=[rng.randrange(m) for _ in range(n)];D=[rng.randrange(2) for _ in range(m)];A=[[0]*m for _ in range(m)]
            for i in range(m):
                for j in range(i+1):A[i][j]=A[j][i]=rng.randrange(2)
            R=[sum((D[cl[i]] if i==j else A[cl[i]][cl[j]])<<j for j in range(n)) for i in range(n)]
            u=feasible(R);v,reason,tests,steps=solve(R)
            assert (u is None)==(v is None),(R,u,v,reason)
            count[reason]+=1;count['compressed']+=steps>0
    print('5000 exact equivalence tests',count,'seconds',time.monotonic()-t)
if __name__=='__main__':test()
