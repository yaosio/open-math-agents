"""Rational upper certificates from essential excursion causal-chain decomposition.
A shortest plan's strict excursions inject into essential dependent moves.
Choose one such move per nonfinal flip. The resulting time-forward graph has
outdegree one except last flip of each used variable, and indegree <=1: disjoint
literal-action chains, one per used variable.

If w(l)=1+sign(l)*y[var(l)], h(p)-h(e)>=w(e) for every eligible dependency arc,
and M>=w(l)+h(l), then for every plan using all variables,
L <= n*M - sum_i h(goal_literal_i) - sum_i goal_i*y_i.
Telescoping along each chain proves this. scipy only DISCOVERS a certificate;
all final inequalities and value are independently checked as Fractions.
"""
import random,sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from rank_sat import bfs,BASE
def upper(n,A,g):
    N=3*n+1;rows=[];rhs=[]
    def sig(l):return 1 if l%2 else -1
    for p,e in A:
        if p//2==e//2:continue
        x=np.zeros(N);x[p]=-1;x[e]+=1;x[2*n+e//2]=sig(e);rows.append(x);rhs.append(-1)
    for l in range(2*n):
        x=np.zeros(N);x[l]=1;x[2*n+l//2]=sig(l);x[-1]=-1;rows.append(x);rhs.append(-1)
    c=np.zeros(N);c[-1]=n
    for i in range(n):c[2*i+(g>>i&1)]-=1;c[2*n+i]-=g>>i&1
    bd=[(None,None)]*N;bd[0]=(0,0)
    r=linprog(c,A_ub=rows,b_ub=rhs,bounds=bd,method='highs')
    if r.status!=0:return None
    for maxden in (1,100,10000):
        z=[Fraction(float(a)).limit_denominator(maxden)for a in r.x];h=z[:2*n];y=z[2*n:3*n];M=z[-1]
        w=lambda e:1+sig(e)*y[e//2]
        if all(h[p]-h[e]>=w(e)for p,e in A if p//2!=e//2)and all(M>=h[e]+w(e)for e in range(2*n)):
            U=n*M-sum(h[2*i+(g>>i&1)]for i in range(n))-sum((g>>i&1)*y[i]for i in range(n))
            return U,(h,y,M)
    return None
def main():
    rng=random.Random(76);n=7;U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
    print('published 50 bound',upper(n,BASE,bfs(n,BASE)[1]),flush=True)
    count=finite=below=used=0
    for _ in range(120):
        a={x for x in U if rng.random()<rng.uniform(.06,.20)}
        d,g,p=bfs(n,a)
        # Check general certificate only on BFS witnesses using all variables.
        q=g;vars=set()
        while q:u,_,e=p[q];vars.add(e//2);q=u
        b=upper(n,a,g);count+=1
        if b is not None:
            finite+=1
            if len(vars)==n:assert b[0]>=d[g],(b[0],d[g]);used+=1
            if b[0]<51:below+=1
    print('tasks',count,'rational finite certificates',finite,'bound <51',below,'all-used witness comparisons',used,flush=True)
if __name__=='__main__':main()
