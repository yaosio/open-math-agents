"""Explicit even-2-adic plateau that activates permanent prime 3 and
reaches fixed state. This refutes a stronger candidate obstruction, NOT main.
Use factored states; no huge integer expansion.
"""
from math import prod
import json,pathlib
Q=[5,7,11,13]
def factor(n):
    d={};p=2
    while p*p<=n:
        if n%p==0:
            c=0
            while n%p==0:n//=p;c+=1
            d[p]=c
        p+=1 if p==2 else 2
    if n>1:d[n]=1
    return d
def crt(ps,rs):
    x=0;m=1
    for p,r in zip(ps,rs):
        x+=m*((r-x)*pow(m,-1,p)%p);m*=p
    return x,m
A=[];oldused=set();newused={3};labels=set(Q)|{3}
for i,q in enumerate(Q):
    # all old q_j except own appear exactly once; all new own q_i once.
    ps=[2,3]+Q;rs=[1,0 if i<3 else 2]+[-2 if j==i else 0 for j in range(4)]
    r,m=crt(ps,rs)
    for k in range(1,20000):
        a=r+k*m;f=factor(a);g=factor(a+2)
        if max(f.values())>1 or max(g.values())>1:continue
        if set(f)&labels != (set(Q)-{q}|({3} if i<3 else set())):continue
        if set(g)&labels != {q}:continue
        if (set(f)-labels)&oldused or (set(g)-labels)&newused:continue
        oldused|=set(f)-labels;newused|=set(g)-labels
        A.append(a);print(q,a,f,a+2,g);break
    else:raise ValueError(i)
def step(state):
    out={}
    for p,e in state.items():
        if e>1:out[p]=out.get(p,0)+e-1
        for q,k in factor(e).items():out[q]=out.get(q,0)+k
    return {p:e for p,e in sorted(out.items()) if e}
states=[dict(zip(Q,A))]
for _ in range(3):states.append(step(states[-1]))
assert states[0].get(3,0)==0 and states[1][3]==3
assert states[2]==states[3]
assert all(s.get(2,0)==0 for s in states)
for i,s in enumerate(states):print(i,s)
out=pathlib.Path(__file__).resolve().parent.parent/'certificates/plateau-activation.json'
json.dump({'states':states,'old_factors':[factor(a) for a in A],'new_factors':[factor(a+2) for a in A]},open(out,'w'),indent=2)
