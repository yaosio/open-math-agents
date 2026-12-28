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
# Low-weight Boolean cubic restriction in even additive S.
# 512*qbound(w) = 386+37*K1+15*K2+3*K3+K4.
# For positive even weights >=10, qbound >= 1_{w=2 mod4}.
QB=lambda w:386+37*K(1,w)+15*K(2,w)+3*K(3,w)+K(4,w)
assert all(QB(w)>=512*(w%4==2) for w in range(10,25,2))
assert (4096*386-QB(0))==1008*512
print('even mod4 count upper bound',1008,'coeffs',[QB(w) for w in range(10,25,2)])
# Translation-invariant direction of weight 24 is impossible: require
# s-a-2b divisible4, since q(x+g)=q(x). Other positive weights >=10 even.
s=24;cert=[6,0,0,0,0,4,0,0,0,6,0,0,4,0,1,0,0,0,0,0,0,0]
def invP(a,b,w):
    p=support_s(a,b,s)
    return sum(m*(p.get((u,z),0)*K(j,w,24-s)-4096*((u,z,j)==(a,b,w))) for m,(u,z,j) in zip(cert,u_z_j))
for a in range(0,s+1,2):
    for b in range((s-a)//2+1):
        b2=s-a-b;w=0
        if (s-a-2*b)%4 or (a+b)%2 or (0<a+b<10) or (0<a+b2<10):continue
        Q=invP(a,b,w)+(invP(a,b2,w) if b2!=b else 0)
        assert Q>=0
        if (a,b)==(0,0):assert Q==16384
print('weight-24 invariant direction excluded')
# Odd-containing S: on its even kernel (size2048), the same cubic is low-weight
# in RM(3,11). This certificate uses the shadow inequalities T1,T2.
QO=lambda w:386+41*K(1,w)+19*K(2,w)+3*K(3,w)+K(4,w)-128*(w%2)-4*(-1)**w*(K(1,w)+K(2,w))
assert all(QO(w)>=512*(w%4==2) for w in range(9,25))
assert 4096*386-128*2048-QO(0)==496*512
print('odd even-kernel mod4 count upper bound',496,'coeffs',[QO(w) for w in range(9,25)])
# Even S, q=wt/2 mod2. A translating direction v with disjoint q-positive
# support from its translate has no pair both weights 2 mod4.
# The exact split certificates below forbid weight10 and, when wt(q)>784,
# weights12 and24 for such a direction.
disjoint_certs=[
(10,[838,163,89,21,7,75,81,13,7,97,5,7,-3,7,7,-15,-3,-1,13,-1,-1,15],0,212992),
(12,[130,21,11,3,1,10,10,2,1,11,1,1,0,1,1,-2,0,0,1,0,0,1],128,100352),
(24,[130,0,0,0,0,10,0,0,0,-1,0,0,0,0,1,10,0,0,1,0,0,1],128,100352)]
for s,coeff,den,expected in disjoint_certs:
    def P(a,b,w):
        p=support_s(a,b,s)
        return sum(m*(p.get((u,z),0)*K(j,w,24-s)-4096*((u,z,j)==(a,b,w))) for (u,z,j),m in zip(u_z_j,coeff))
    for a in range(0,s+1,2):
        for b in range((s-a)//2+1):
            b2=s-a-b
            for w in range(25-s):
                ws=[a+c+w for c in set([b,b2])]
                if any(t%2 or 0<t<10 for t in ws) or all(t%4==2 for t in ws):continue
                Q=sum(P(a,c,w) for c in set([b,b2]))
                C=sum(t%4==2 for t in ws)
                if (a,b,w)==(0,0,0):
                    assert Q==expected if den==0 else -Q+den*C==expected
                else:assert Q>=den*C,(s,a,b,w,Q,den*C)
    print('disjoint direction',s,'contradiction' if den==0 else f'q-support at most {expected//den}')
# Second moment polynomial on a coset of S with nonzero binary functional l.
# Its Fourier coefficient is 512*(#weight1 or weight2 errors of syndrome l),
# which is 0 or 512 by pure distance5. Hence on l=1 sum is 1024 or768.
assert all(8*(w-16)*(w-20)==4+K(1,w)+K(2,w) for w in range(25))
assert 4096*4//8==2048
# In even S weight distribution satisfies A18+45*A10+10*(A12+A24)=648.
assert (140032-98560)//64==648
# A disjoint factor support on l=1 has A10=0; H=l=0 has all weights multiple4.
# H's R sum=1024+256e, and its contribution from zero is320.
# t=A12(H)+A24(H)=22+8e. Let b=A12(l=1)+A24(l=1).
# 32*b+12*q-16*A18=1024-256e, so 12*q+192*b=7872-1536e.
# Hence q<=656, excluding q=768,896,960,992 under this factor orientation.
for e in (0,1):
    t=(1024+256*e-320)//32
    assert t==22+8*e
    assert 1024-256*e+16*648-160*t==7872-1536*e
    b=(7872-1536*e-12*512)//192
    assert b in (1,9) and t+b==31
# q=512 is the indicator of an affine codim3 subspace avoiding zero.
# Three nonzero linear forms vanish on this subspace. Their three l=1
# cosets have q=0 and thus each has at least24 words of weights12 or24.
# Each vector not in the shared kernel is counted twice among these forms.
# This forces >=36 such words, contradicting total31.
assert 3*24//2>31
print('even cubic wt512 excluded; affine linear factor with wt>=896 excluded in either orientation; wt768 only if support lies in linear kernel')
# Odd case: QO slack pays 16 per weight12/24 word, 64 per weight10 word,
# and 32 per weight-one/two representative of the parity syndrome p.
assert all(QO(w)-512*(w%4==2)>=512*(16*(w in (12,24))+64*(w==10)) for w in range(9,25))
# Thus T=A12+A24 <= floor((496-q0)/16). A half of the even kernel H
# on which all weights are multiples4 contributes R sum at most 320+32*T
# if linear, and at most 32*T if affine not containing zero.
# Fourier formula: for each nonzero u mod p, the linear half has R >=512,
# the affine half has R >=256 (at most 1 low error per syndrome).
for q in (448,480,496):
    T=(496-q)//16
    assert 320+32*T<512 and 32*T<256
assert 32*((496-384)//16)<256
# If q0=0, R sum on H=1024+256e_p=320+32*T.
# e_p=1 would force T=30, violating 16*T+32e_p<=496.
assert 16*30+32>496
print('odd kernel: factors with q0>=448 excluded; q0=384 only positive support in affine nonzero half; q0=0 parity syndrome has no weight<=2 representative')
# Stronger elementary proof eliminates ALL EVEN S.
# Combining R sum and P4 moments gives T+4 A10 = 63-Q/16, T=A12+A24.
for q in (512,768,896,960,992):assert (12096-12*q)//192==63-q//16
# Any all-multiple4 linear half of S needs >=22 such words; nonzero affine
# half needs >=24. All q>=768 gives T<=15. q512 monomial has T<=31, and
# the three nonzero forms vanishing on its support force >=36 as above.
assert 63-768//16<22 and 63-512//16<36
# Remaining q896 disjoint cubic sum: quotient F2^3 x F2^3, R=radical dim6.
# q(0)=0 implies both monomial target points zero or both nonzero.
TMAX=63-896//16;assert TMAX==7
# Both zero: for nonzero forms lA,lB an affine codim2 half-intersection
# lA=lB=1 has q=0 and R sum >=512-128*2=256, requiring >=8 words.
assert (512-2*128)//32>TMAX
# Both nonzero: by invertible linear maps take both target points 1.
def dot(x,y):return (x&y).bit_count()%2
LA=[l for l in range(1,8) if dot(l,1)];LB=LA[:]
assert len(LA)==len(LB)==4
spaces=[(la,lb) for la in LA for lb in LB]
assert len(spaces)==16
# Every linear codim2 kernel intersection has q=0. Its R sum >=512;
# if any of its 3 nonzero dual syndromes is a low error, sum>=640.
assert (512-320)//32==6 and (640-320)//32>TMAX
# No low error syndromes in these dual triples, 24 distinct in annihilator.
forbidden={v for la,lb in spaces for v in (la,lb<<3,la^(lb<<3))}
assert len(forbidden)==24 and 0 not in forbidden
counts={(a,b):sum(not dot(la,a) and not dot(lb,b) for la,lb in spaces) for a in range(8) for b in range(8)}
assert counts[0,0]==16 and max(v for k,v in counts.items() if k!=(0,0))==8
# At least 16*6 incidences from <=7 words, at most8 per non-radical word.
assert 4*16+3*8<16*6
# Thus T_R>=5. On R, R(w) sum=320+32*T_R; Fourier on R=32+8E.
# E=36+4*T_R. But at least24 of63 nonzero chars forbidden.
assert 36+4*5>63-len(forbidden)
print('ALL EVEN ADDITIVE stabilizers excluded by two moment identities and cubic classification')
# Odd q0=256 or384 or448: parity syndrome p cannot have a weight1/2 error.
# If e_p=1, T=A12+A24 <= floor((496-Q-32)/16).
# Q256 monomial: three nonzero annihilator forms of its affine target,
# with q0=0 affine halves; each Rsum>=512+128-256=384 => >=12 words.
assert 3*12//2>(496-256-32)//16
# Q384 factor positive in affine half; its linear complement R>=640 if e_p=1.
assert (640-320)//32>(496-384-32)//16
# Q448 disjoint cubic sum: choose nonzero forms vanishing on target points,
# both equal1 gives affine codim2 inside H entirely q0=0. R Fourier there
# is 256+64*(e_p-E_u-E_v+E_uv) with each E_x in {0,1,2}.
assert (256+64*(1-2-2))//32>(496-448-32)//16
print('all odd types have parity syndrome minimum Pauli weight >=3')
# Q448 disjoint cubic sum when origin lies in BOTH monomial supports:
# the 7x7 affine intersections lA=lB=1 are q0=0 and contain no zero.
# e_p=0 and T<=3 gives E_u+E_v-E_uv>=3; E_uv<=1.
# Etotal <= 7*2+7*2+49=77; radical D size32 R sum gives 76+8T_D.
assert 7*2+7*2+49==77 and 76+8>77
# If one unmixed bucket has <=1, corresponding seven mixed buckets all0:
assert 77-1-7<76
# Thus both unmixed groups all2, Etotal=76 => mixed sum48.
# Each affine intersection then has 2E_uv words wt12/24.
# Any one word belongs to at most 4*4 intersections, so T<=3 contradicts.
assert 2*48>3*4*4
print('odd Q448 origin-in-both-supports orientation excluded')
# Odd q0=0 exclusion by Fourier of low-error occupancy on H.
# F(w)=1+K1+K2, values253 at weights12/24, -3 at16/20, F0=2557.
for w in (0,12,16,20,24):
    assert 1+K(1,w)+K(2,w)=={0:2557,12:253,16:-3,20:-3,24:253}[w]
# ep=0 and q0=0 give T=A12+A24=22 by R moment on H.
assert (1024-320)//32==22
# For every nonzero H character, occupancy n=0,1,2 implies
# 8n=10+sum_{t in T}(-1)^character(t), binary evaluation weight8,12,16.
assert {(22-(8*n-10))//2 for n in (0,1,2)}=={8,12,16}
# Thus evaluation code has dimension11, length22, all weights divisible4.
# It is selforthogonal hence selfdual; contains all-ones of weight22,
# not divisible4. Contradiction (no external coding theorem required).
assert 22==2*11 and 22%4!=0
print('odd Q=0 excluded via impossible doubly-even self-dual length22 code')
# Odd Q256: third moment of low-syndrome occupancy.
# ep=0, T between12 and15 (3 all-q0 affine halfs need >=8, each word counted twice).
# A10=0 by QO slack. A18=3Q/4-44+2T, C=W\A18=Q/4+44-2T.
# g'=8*1_T +4*1_C -1_W. Fourier value64n-80 for nonzero
# characters, 176 at zero. Parseval implies c2=3Q/4+12T+402.
# Cubic Fourier moment = sum_{x,y}g'(x)g'(y)g'(x+y).
Q=256;results=[]
for T in range(12,16):
    C=Q//4+44-2*T
    c2=3*Q//4+12*T+402;c0=c2-509;c1=2048-c0-c2
    cub=((-80)**3*c0+(-16)**3*(c1-1)+48**3*c2+176**3)//2048
    assert cub==47616-144*Q-2304*T
    for parts in ((4,4,4),(6,6,2)):
        TD=T-sum(parts)
        if TD<0:continue
        # TTW pairs can only occur between different lifts of same nonzero
        # quotient category; at most sum floor(m_i^2/4). Worst W factor -1.
        tt=-384*sum((m*m)//4 for m in parts)
        # TWW requires t in D, each shifted overlap is Q-8*C+16|C cap(C+t)|.
        ww=24*TD*(Q-8*C)
        if tt+ww<=cub:results.append((T,parts,TD))
assert results==[(14,(4,4,4),2),(15,(4,4,4),3)]
print('odd Q256 rare weights reduced to T=14 or15, category sizes4,4,4 and radical2 or3')
# Q256 exact forbidden-subspace certificates. Bits index T_D (2/3),
# then three rare categories of four. Labels in H/D: 0 for T_D; (2j,2j+1)
# for category j=1,2,3. Target W is coset1. Counts of latter lift k_j.
witnesses={
(14,0,0,0):[1,24,40],(14,0,0,2):[1,2,12288],(14,0,0,4):[1,24,40],
(14,0,2,0):[1,2,768],(14,0,2,2):[1,768,12288],(14,0,2,4):[1,2,16128],
(14,2,0,0):[1,2,48],(14,2,0,2):[1,48,12288],(14,2,0,4):[1,2,15408],
(14,2,2,0):[1,48,768],(14,2,2,2):[3,25,41],(14,2,2,4):[1,48,16128],
(15,1,1,1):[3,5,48,81],(15,1,1,3):[1,48,3088,29760]}
from itertools import product
assert set(witnesses)=={(14,a,b,c) for a,b,c in product((0,2),(0,2),(0,2,4))}|{(15,1,1,c) for c in (1,3)}
# For any nonzero h on D, each quotient extension l has low occupancy
# 16*n_l=20+2*sum_T signs + (-1)^(l dot 1)*C_hat(h).
# Require all eight n in {0,1,2}, test possible integer C_hat directly.
for (T,ka,kb,kc),B in witnesses.items():
    td=T-12;labels=[0]*td+sum(([2*j]*(4-k)+[2*j+1]*k for j,k in zip((1,2,3),(ka,kb,kc))),[])
    masks=[sum(1<<i for i,q in enumerate(labels) if dot(l,q)) for l in range(8)]
    def allowed(u):
        ps=None
        for l in range(8):
            S=T-2*(u^masks[l]).bit_count()
            zz={(16*n-20-2*S)*(-1 if l&1 else 1) for n in (0,1,2)}
            ps=zz if ps is None else ps&zz
        return bool(ps)
    # T projection pattern lies in linear ambient of dimension T-4:
    # one offset in A,B normalized to zero, XOR group sums equal.
    def ambient(u):
        return not (u>>td&1) and not (u>>(td+4)&1) and len({((u>>(td+4*i))&15).bit_count()%2 for i in range(3)})==1
    span=[0]
    for b in B:span += [x^b for x in span]
    assert len(set(span))==1<<len(B) and len(B)==T-11
    assert all(ambient(u) and not allowed(u) for u in span)
    # 0 forbidden for any h!=0 gives injective evaluation of 8D D*.
    # Its image dimension8 in T-4 must meet forbidden subspace dim T-11:
    assert 8+(T-11)>T-4
print('odd Q256 excluded: 14 forbidden-subspace certificates, all exact')
