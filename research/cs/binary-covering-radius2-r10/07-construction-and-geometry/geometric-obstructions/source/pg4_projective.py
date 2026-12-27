"""PG(4,4) exact 16-point saturating-set symmetry restriction.
GF(4) encoded 0,1,w,w+1 as 2-bit integers, w^2=w+1.
No random search; canonical augmentation fixes projective basis and uses monomial stabilizers.
"""
from itertools import combinations,permutations,product
from collections import Counter
import numpy as np
import argparse,time,pathlib,json,math

MUL=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
INV=(0,1,3,2)
DIM=5
V=1<<(2*DIM)
def mul(x,s):
    return sum(MUL[(x>>(2*i))&3][s]<<(2*i)for i in range(DIM))
SCL=[[mul(x,s)for x in range(V)]for s in range(4)]
def norm(x):
    if not x:return 0
    i=(x&-x).bit_length()-1
    a=(x>>(i//2*2))&3
    return SCL[INV[a]][x]
NORM=[norm(x)for x in range(V)]
PTS=sorted(set(NORM)-{0});N=len(PTS);assert N==341
IDX={p:i for i,p in enumerate(PTS)}
ALL=(1<<N)-1
PBIT=[1<<i for i in range(N)]
BASIS=tuple(IDX[1<<(2*i)]for i in range(DIM))
LINE=[[0]*N for _ in range(N)]
for i,j in combinations(range(N),2):
    u,v=PTS[i],PTS[j]
    B=PBIT[i]|PBIT[j]
    for s in (1,2,3):B|=PBIT[IDX[NORM[u^SCL[s][v]]]]
    assert B.bit_count()==5;LINE[i][j]=LINE[j][i]=B
for i in range(N):LINE[i][i]=PBIT[i]
def dot(x,y):
    z=0
    for i in range(DIM):z^=MUL[x&3][y&3];x>>=2;y>>=2
    return z
HYP=[sum(PBIT[i]for i,p in enumerate(PTS)if dot(p,h)==0)for h in PTS]
assert all(H.bit_count()==85 for H in HYP)
PHYP=[[i for i,H in enumerate(HYP)if H>>p&1]for p in range(N)]
assert all(len(L)==85 for L in PHYP)

def cover(S):
    B=sum(PBIT[p]for p in S)
    for p,q in combinations(S,2):B|=LINE[p][q]
    return B
def check(S):
    return len(S)==16 and len(set(S))==16 and cover(S)==ALL
def witness(S):
    assert check(S)
    X={0}
    for p in S:
        for s in (1,2,3):X.add(SCL[s][PTS[p]])
    assert len(X)==49 and {u^v for u in X for v in X}==set(range(1024))
    path=pathlib.Path(__file__).with_name('pg4-witness.json')
    path.write_text(json.dumps(sorted(X-{0})));print("VERIFIED 48-COLUMN WITNESS",path,flush=True)

def monomial_maps():
    # projective actions preserving set of basis points: coordinate perms + nonzero scalings mod common scalar.
    arr=np.empty((math.factorial(DIM)*3**(DIM-1),N),dtype=np.uint16)
    raw=np.array(PTS,dtype=np.uint16)
    D=np.array([(raw>>(2*i))&3 for i in range(DIM)])
    mt=np.array(MUL,dtype=np.uint16); nt=np.zeros(V,dtype=np.uint16)
    for x in range(1,V):nt[x]=IDX[NORM[x]]
    j=0
    for perm in permutations(range(DIM)):
        for scal0 in product((1,2,3),repeat=DIM-1):
            scal=(1,)+scal0
            x=np.zeros(N,dtype=np.uint16)
            for i in range(DIM):x|=mt[D[perm[i]],scal[i]]<<(2*i)
            arr[j]=nt[x];j+=1
    assert j==9720
    return arr

def hyp_ok(S,C,verbose=False):
    t=len(S);B=sum(PBIT[p]for p in S);r=16-t
    for H in HYP:
        i=(H&B).bit_count()
        if i>8:return False
        o=t-i;maxi=min(8,i+r)
        # Current inside/outside deficit counting waste. Coverage is monotone subadditive per new pair.
        outside_w=o+3*i*o+2*math.comb(o,2)-(C&~H).bit_count()
        nearest=min(max(i,4),maxi)
        if outside_w>2*nearest*(8-nearest):return False
        inside_w=i+3*math.comb(i,2)+math.comb(o,2)-(C&H).bit_count()
        if inside_w>max(2*(i-4)**2+3,2*(maxi-4)**2+3):return False
    return True

def add(C,S,p):
    U=C|PBIT[p]
    for q in S:U|=LINE[p][q]
    return U
def waste(t,C):
    return t+3*math.comb(t,2)-C.bit_count()

def stats_levels(depth=8,cap=100000,secs=30):
    t0=time.monotonic();G=monomial_maps();print("monomial group",len(G),"build sec",round(time.monotonic()-t0,3),flush=True)
    count=Counter();cuts=Counter();nodes=0;limit=t0+secs
    def search(S,C,G,last):
        nonlocal nodes
        nodes+=1;count[len(S)]+=1
        if nodes>cap or time.monotonic()>limit:return False
        t=len(S)
        if t==16:
            if check(S):witness(S);return False
            return True
        if t>=depth:return True
        # lower bound via monotonic single-point incremental waste
        chosen=set(S);cand=[]
        for p in range(last+1,N):
            if p in chosen:continue
            U=add(C,S,p);w=waste(t+1,U)
            if w<=35:cand.append((p,U,w))
        r=16-t
        if len(cand)<r or waste(t,C)+sum(sorted(w-waste(t,C)for _,_,w in cand)[:r])>35:
            cuts["future-waste"]+=1;return True
        # G fixes chosen ordered extras (basis setwise). At each step only orbit-min representatives are needed.
        # Increasing p is sound by choosing the smallest orbit-min among an extension under current G.
        for p,U,w in cand:
            if G[:,p].min()!=p:cuts["sym"]+=1;continue
            S1=S+(p,)
            if not hyp_ok(S1,U):cuts["hyperplane"]+=1;continue
            if not search(S1,U,G[G[:,p]==p],p):return False
        return True
    exhausted=search(BASIS,cover(BASIS),G,-1)
    print("counts",dict(count),"cuts",dict(cuts),"nodes",nodes,"sec",round(time.monotonic()-t0,3),"exhausted",exhausted,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--depth',type=int,default=8);p.add_argument('--cap',type=int,default=100000)
    p.add_argument('--secs',type=float,default=30);a=p.parse_args()
    print("points",N,"hyperplanes",len(HYP),"basis coverage",cover(BASIS).bit_count(),flush=True)
    stats_levels(a.depth,a.cap,a.secs)
