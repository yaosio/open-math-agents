#!/usr/bin/env python3
"""Independent integer replay of the low-weight stabilizer exclusions.
A_i counts binary-additive isotropic stabilizer vectors of weight i.
MacWilliams normalizer enumerator B_j = sum A_i K_j(i)/4096.
d>=5 => B_j=A_j for j<=4. Shadow nonnegativity from parity character.
"""
from math import comb
def K(j,i,n=24):
    return sum((-1)**h*3**(j-h)*comb(i,h)*comb(n-i,j-h) for h in range(max(0,j-(n-i)),min(j,i)+1))
certs=[
 (141126,[18435,8161,1401,467],[6180,4420,240,80],-406855680,171196416,{1:394997760,3:276566016}),
 (9846,[995,401,81,27],[140,140],-28385280,11943936,{2:15775744}),
 (7658,[845,383,63,21],[180,180],-22077440,9289728,{4:7655424})]
for c,f,t,z,bound,lower in certs:
    vals=[c+sum(f[j-1]*(K(j,i)-4096*(i==j)) for j in range(1,5))-sum(t[j-1]*(-1)**i*K(j,i) for j in range(1,len(t)+1))+z*(i==0) for i in range(25)]
    assert all(x>=0 for x in vals)
    assert all(vals[i]>=v for i,v in lower.items())
    assert c*4096+z==bound and all(v>=0 for v in t)
    print('verified:',{i:bound//v for i,v in lower.items()},'P=',vals)

# Refined split MacWilliams contradiction for the only remaining degenerate case.
# One weight-four word may be normalized by local Clifford to ZZZZ.
# a=#X/Y on its four coordinates is even by commutation; b=#Z; w=outside support.
terms={
(0,0,0):1057,(0,0,1):131,(0,0,2):61,(0,0,3):9,(0,0,4):3,
(0,1,0):130,(0,1,1):65,(0,1,2):10,(0,1,3):3,
(0,2,0):81,(0,2,1):11,(0,2,2):3,
(2,0,0):54,(2,0,1):12,(2,0,2):4,
(2,1,0):31,(2,1,1):4,(4,0,0):23}
def poly_mul(p,q):
    r={}
    for (i,j),x in p.items():
        for (k,l),y in q.items():r[i+k,j+l]=r.get((i+k,j+l),0)+x*y
    return r
def support(a,b):
    p={(0,0):1}
    for _ in range(4-a-b):p=poly_mul(p,{(0,0):1,(0,1):1,(1,0):2})
    for _ in range(b):p=poly_mul(p,{(0,0):1,(0,1):1,(1,0):-2})
    for _ in range(a):p=poly_mul(p,{(0,0):1,(0,1):-1})
    return p
P={}
for a in range(0,5,2):
    for b in range(5-a):
        s=support(a,b)
        for w in range(21):
            P[a,b,w]=sum(m*(s.get((u,z),0)*K(j,w,20)-4096*((u,z,j)==(a,b,w))) for (u,z,j),m in terms.items())
            if a+b+w>4:assert P[a,b,w]>=0,(a,b,w,P[a,b,w])
assert P[0,0,0]+P[0,4,0]==176128
print('split certificate verified', len(P),'types, positive fixed contribution',P[0,0,0]+P[0,4,0], 'other high coefficients min',min(v for (a,b,w),v in P.items() if a+b+w>4))
# Even S (GF4 linear or binary subcode of a GF4 Hermitian self-dual parent):
# dual distance 5 gives first four moments of Binomial(24,3/4).
def P4(w):return (w-14)*(w-16)*(w-20)*(w-22)
tot=sum(comb(24,w)*3**w*P4(w) for w in range(25))*4096
assert tot%4**24==0
tot//=4**24
assert tot==140032 and P4(0)==98560
vals={w:P4(w) for w in range(6,25,2)}
assert all(x>=0 for x in vals.values())
print('even moment',tot-P4(0),vals)
# Odd-containing pure S: parity is a nonzero F2-linear functional on S.
vals=[1094+115*K(1,i)+49*K(2,i)+9*K(3,i)+3*K(4,i)-320*(i%2)-20*(-1)**i*(K(1,i)+K(2,i))-3153920*(i==0) for i in range(25)]
assert vals[0]==0 and min(vals[5:])>=0
bound=1094*4096-320*2048-3153920
assert bound==671744 and vals[5]>bound
print('odd minweight 6',bound,vals[5:9])
# Translate by a chosen even word g of weight s; paired counts equal.
def support_s(a,b,s):
    p={(0,0):1}
    for count,q in [(s-a-b,{(0,0):1,(0,1):1,(1,0):2}),(b,{(0,0):1,(0,1):1,(1,0):-2}),(a,{(0,0):1,(0,1):-1})]:
        for _ in range(count):p=poly_mul(p,q)
    return p
u_z_j=[(u,z,j) for u in range(0,5,2) for z in range(5-u) for j in range(5-u-z)]
for s,coeff,fixed in [(6,[682,103,49,9,3,57,47,7,3,64,5,3,3,3,0,-1,3,1,17,1,1,15],544768),(8,[630,95,45,9,3,81,43,7,3,57,5,3,3,3,3,27,3,1,17,1,1,15],184320)]:
    assert len(coeff)==len(u_z_j)
    def P_s(a,b,w):
        p=support_s(a,b,s)
        return sum(m*(p.get((u,z),0)*K(j,w,24-s)-4096*((u,z,j)==(a,b,w))) for (u,z,j),m in zip(u_z_j,coeff))
    count=0
    for a in range(0,s+1,2):
        for b in range((s-a)//2+1):
            for w in range(25-s):
                if (a+b+w)%2:continue
                b2=s-a-b
                Q=P_s(a,b,w)+(P_s(a,b2,w) if b2!=b else 0)
                if a+b+w>5:assert Q>=0,(s,a,b,w,Q)
                if (a,b,w)==(0,0,0):assert Q==fixed
                count+=1
    print('even exclusion',s,'checked types',count,'fixed',fixed)
# Odd-containing S: translation by a fixed word (of either parity).
for s,coeff,h,sh,D in [
(6,[266,41,19,3,1,57,19,3,1,28,3,1,3,1,0,35,3,1,11,1,1,9],64,{(0,0,1):4,(0,0,2):4,(0,1,0):20,(0,1,1):4,(0,2,0):4,(2,0,0):20},49152),
(7,[728,107,55,9,3,65,53,7,3,55,5,3,6,3,0,9,3,1,5,1,1,3],0,{(1,0,0):4,(1,0,1):4,(1,1,0):4},38912),
(8,[12122,1821,847,135,45,2127,845,133,45,1015,131,45,129,45,45,1149,129,43,299,43,43,213],0,{(0,0,0):32,(0,0,1):172,(0,0,2):172,(0,1,0):225,(0,1,1):172,(0,2,0):172,(0,3,0):45,(2,0,0):225,(2,2,0):45,(4,1,0):45,(6,0,0):45},1527808)]:
    def P_s(a,b,w):
        p=support_s(a,b,s)
        return sum(m*(p.get((u,z),0)*K(j,w,24-s)-4096*((u,z,j)==(a,b,w))) for (u,z,j),m in zip(u_z_j,coeff)) + h*((a+b+w)%2)-sum(m*(-1)**(a+b+w)*p.get((u,z),0)*K(j,w,24-s) for (u,z,j),m in sh.items())
    assert all(m>=0 for m in sh.values())
    count=0
    for a in range(0,s+1,2):
        for b in range((s-a)//2+1):
            for w in range(25-s):
                b2=s-a-b
                Q=P_s(a,b,w)+(P_s(a,b2,w) if b2!=b else 0)
                if a+b+w>5:assert Q>=0,(s,a,b,w,Q)
                if (a,b,w)==(0,0,0):assert Q-2048*h==D
                count+=1
    print('odd exclusion',s,'checked types',count,'fixed excess',D)
# GF(4)-linear stabilizer: Hermitian form vanishes because all scalar multiples
# occur and trace symplectic form vanishes. Normalize a chosen word g to 1 on
# its support. The support symbol counts have identical parity, and translation
# by multiples of g plus multiplication by nonzero scalars induces A4.
from itertools import permutations
perms=[p for p in permutations(range(4)) if sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2==0]
assert len(perms)==12
terms4=[(0,0,4,0),(0,2,2,0),(1,1,1,0),(1,1,1,1),(0,0,2,0),(0,0,2,1),(0,0,2,2),(0,0,0,0),(0,0,0,1),(0,0,0,2),(0,0,0,3),(0,0,0,4)]
def symbol_poly(r):
    p={(0,0,0):1}
    for a,o in enumerate(r):
        for _ in range(o):
            new=dict(p)
            for v,x in p.items():
                if sum(v)==4:continue
                for k in range(1,4):
                    z=list(v);z[k-1]+=1;z=tuple(z)
                    new[z]=new.get(z,0)+x*(-1 if a and a!=k else 1)
            p=new
    return p
for s,coeff,fixed in [
(10,[21,9,9,1,75,15,9,1014,187,93,21,7],946176),
(14,[21,9,9,1,99,15,9,726,139,69,21,7],73728),
(18,[9,13,13,5,199,43,13,1166,167,65,9,3],61440),
(22,[21,9,9,1,147,15,9,726,43,21,0,0],73728)]:
    seen=set();count=0
    for a in range(s+1):
        for b in range(s-a+1):
            for c in range(s-a-b+1):
                d=s-a-b-c;r=(a,b,c,d)
                if len({x%2 for x in r})!=1 or r in seen:continue
                O={tuple(r[j] for j in p) for p in perms};seen.update(O)
                polys={rr:symbol_poly(rr) for rr in O}
                for w in range(25-s):
                    if any((s-rr[0]+w)%2 or (0<s-rr[0]+w<10) for rr in O):continue
                    Q=sum(m*(polys[rr].get((b1,c1,d1),0)*K(j,w,24-s)-4096*(rr==(s-b1-c1-d1,b1,c1,d1) and w==j)) for rr in O for (b1,c1,d1,j),m in zip(terms4,coeff))
                    assert Q>=0,(s,O,w,Q)
                    if (s,0,0,0) in O and w==0:assert Q==fixed
                    count+=1
    print('GF4 exclusion',s,'admissible orbit-weight pairs',count,'mandatory',fixed)
assert 41472%640!=0
print('GF4 linear impossible: moment residual 41472 not divisible by 640')
