"""Exact projected layer0 filter for order3 fixed2D: two 5-frames secant-overlap budget."""
from pg4_i8 import PTS,IDX,NORM,SCL,LINE,I2P,ALL,BASIS,cover,bits
from itertools import permutations,product,combinations
import numpy as np,time,argparse,json,pathlib
F0=tuple(BASIS)+(IDX[NORM[sum(1<<(2*i)for i in range(4))]],)
C0=cover(F0);assert C0.bit_count()==35

def frame_group():
    maps=[]
    for perm in permutations(F0):
        q=[PTS[i]for i in perm]
        coeff=None
        for ss in product((1,2,3),repeat=4):
            z=0
            for x,s in zip(q[:4],ss):z^=SCL[s][x]
            if z==q[4]:coeff=ss;break
        assert coeff is not None
        cols=[SCL[s][x]for x,s in zip(q[:4],coeff)]
        P=[]
        for p in PTS:
            z=0
            for i,c in enumerate(cols):z^=SCL[(p>>(2*i))&3][c]
            P.append(IDX[NORM[z]])
        assert set(P[i]for i in F0)==set(F0);maps.append(P)
    return np.array(maps,dtype=np.uint8)

def run(budget,cap=1000000,secs=30):
    G=frame_group();assert len(G)==120
    n=0;counts=[0]*6;out=[];t0=time.monotonic()
    def dfs(S,C,G,last):
        nonlocal n
        n+=1;counts[len(S)]+=1
        if n>cap or time.monotonic()-t0>secs:return False
        if len(S)==5:
            out.append(S);return True
        for p in range(last+1,85):
            if G[:,p].min()!=p:continue
            U=C|I2P[p]
            for q in S:U|=LINE[p][q]
            # max increment iff no collinear triple or coplanar quadruple
            if U.bit_count()!=len(S)+1+3*((len(S)+1)*len(S)//2):continue
            if (U&C0).bit_count()>budget:continue
            if not dfs(S+(p,),U,G[G[:,p]==p],p):return False
        return True
    done=dfs((),0,G,-1)
    print('budget',budget,'counts',counts,'nodes',n,'seconds',round(time.monotonic()-t0,3),'exhausted',done,flush=True)
    if out:pathlib.Path(__file__).with_name(f'frame_overlap_{budget}.json').write_text(json.dumps(out))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--budget',type=int,default=2);p.add_argument('--cap',type=int,default=1000000);p.add_argument('--secs',type=float,default=30)
    a=p.parse_args();run(a.budget,a.cap,a.secs)
