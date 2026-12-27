from fractions import Fraction as Q
assert Q(Q(48**4+348*8**4,512)-48**2,4)==2712
assert Q(Q(128*12**4+384*4**4,512)-48**2,4)==768
assert Q(Q(48**3+58*8**3,512)-48,2)==113
assert 2712-4*1015+4*464<768
for d in range(25):
    b=136-8*d
    for a in range(max(0,b)+1):
        p=[147-16*d,217+8*d,147+8*d]
        f=[b-a,a,48+16*d+3*a,328-8*d-3*a]
        if min(p+f)<0:continue
        assert sum(p)==511 and sum(f)==512
        assert sum(c*w for c,w in zip(p,[0,-8,8]))==-560
        assert sum(c*w for c,w in zip(f,[-12,12,-4,4]))==-512
        assert Q(sum(c*w*w for c,w in zip(p,[0,-8,8]))+48**2,512)==50+2*d
        assert Q(sum(c*w*w for c,w in zip(f,[-12,12,-4,4])),512)==50-2*d
        m2=Q(Q(49**4+sum(c*w**4 for c,w in zip(p,[1,-7,9])),512)-(49+2*d)**2,4)
        r2=Q(Q(sum(c*w**4 for c,w in zip(f,[-11,13,-3,5])),512)-(49-2*d)**2,4)
        assert m2==2940-14*d-d*d and r2==474+6*a-10*d-d*d
        assert r2-(m2-4*(1176-d)+4*511)==194+6*a>0
print('linear nonzero q: both centroid cases exact identities verified')
