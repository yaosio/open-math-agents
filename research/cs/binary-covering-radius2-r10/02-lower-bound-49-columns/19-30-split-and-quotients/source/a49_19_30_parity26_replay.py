"""Exact no-dependency replay: cap11,m<=4 A49 split19/30 has at least28 odd excesses."""
from itertools import product
from math import comb
B,T,S,D,C,E=30,19,26,16,6,58
# x=Bhat,y=That,u=Shat; v=Dhat,w=Chat.
# Equalities sum x²=512B-B² etc. Inequalities for cross products follow Parseval.
for zero in [True,False]:
    vals=[]
    for x,y,u in product(range(-B,B+1,2),range(-T,T+1,2),range(-S,S+1,2)):
        if y%4!=T%4 or abs(x)+abs(y)>11 or abs(x*y)>E: continue
        if zero and x%4!=B%4: continue
        if (x%4==B%4)!=(u%4==S%4):continue
        v=(x*y-u)//2;w=(u*y+x)//2
        if abs(v)>D or v%2!=D%2 or abs(w)>C or w%2!=C%2:continue
        eq=[1,x*x,y*y,u*u,v*v]
        ge=[-u*v,-(u*u-S)//2,-(y*y-T)//2,-u*w]
        ef=[0,-169,0,-659,260] if zero else [0,-520,0,-647,520]
        eg=[676,216,1352,520] if zero else [2483,3672,936,1443]
        vals.append(sum(a*b for a,b in zip(eq,ef))+sum(a*b for a,b in zip(ge,eg)))
    rhs=[511,512*B-B*B,512*T-T*T,512*S-S*S,512*D-D*D]
    lim=[S*D,comb(S,2),comb(T,2),S*C]
    total=sum(a*b for a,b in zip(ef,rhs))+sum(a*b for a,b in zip(eg,lim))
    assert min(vals)>=0 and total<0
    print(zero,len(vals),min(vals),total)
# Upper support exclusion, no origin placements: cross terms again have nonnegative Parseval.
for zero in [True,False]:
    for S in range(38 if zero else 50,59,2):
        D=(58-S)//2; cap=S+8*D  # D binary, all D overlap S gives largest energy.
        vals=[]
        for x,y,u in product(range(-B,B+1,2),range(-T,T+1,2),range(-S,S+1,2)):
            if y%4!=T%4 or abs(x)+abs(y)>11 or abs(x*y)>E:continue
            if zero and x%4!=B%4:continue
            if (x%4==B%4)!=(u%4==S%4):continue
            v=(x*y-u)//2
            if abs(v)>D or v%2!=D%2:continue
            ge=[-(y*y-T)//2,-x*v,-x*u,(x*y)**2]
            ef=[-1881,-1000] if zero else [-3,0]
            eg=[1800,2280,1140,589] if zero else [0,4,2,1]
            vals.append(ef[0]*x*x+ef[1]*y*y+sum(a*b for a,b in zip(eg,ge)))
        total=ef[0]*(512*B-B*B)+ef[1]*(512*T-T*T)+sum(a*b for a,b in zip(eg,[comb(T,2),B*D,B*S,512*cap-E*E]))
        assert min(vals)>=0 and total<0
        print('upper',zero,S,len(vals),min(vals),total)
