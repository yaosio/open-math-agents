from itertools import combinations,combinations_with_replacement
from collections import Counter
from agent_signed_fourplanes_r8_cover import cover,dif
from agent_signed_fourplanes_r7_cover import can,sumset,shift
import time
N=128;MASK=(1<<N)-1
X=(0,1,2,4,8,16,3,28);DX=dif(X);XC=can(X)
def generate():
    P=sorted({tuple(sorted((0,a,b,a^b)))for a,b in combinations(range(1,32),2)if not (DX&((1<<a)|(1<<b)|(1<<(a^b))))})
    assert len(P)==6
    out={}
    for ps in combinations_with_replacement(P,4):
        v={0}
        for p in ps:
            for z in p:v|={x^z for x in v}
        if len(v)<16:continue
        s=0 if len(v)==32 else min(set(range(32))-v)
        B=tuple(p+(i<<5)for i in range(3)for p in ps[i])+tuple((p^s)+96 for p in ps[3])
        DB=dif(B)
        if any(all((b^d)in B for b in B)for d in range(1,N)if DB>>d&1):continue
        out.setdefault(DB,B)
    return out
def case(B,DB,cap=1000000):
    C=[x for x in range(1,N)if not(DB>>x&1)]
    tiles=set()
    def visit(T):
        if sumset(T,X).bit_count()>=56:tiles.add(can(T))
        return False
    s,n,r=cover(B,[0],C,N,visit,cap)
    if s is None:return None,n,r,0,0
    # All four must have pair sums≥56, so they can't be same normalized tile.
    # X itself excluded by the filter, and stays as fixed fourth tile.
    tiles=sorted(tiles)
    adj=[set()for _ in tiles];D=[dif(t)for t in tiles]
    for i,j in combinations(range(len(tiles)),2):
        if sumset(tiles[i],tiles[j]).bit_count()>=56:adj[i].add(j);adj[j].add(i)
    ntri=passD=0;rootpossible=0
    for i in range(len(tiles)):
        for j in adj[i]:
            if j<=i:continue
            for k in adj[i]&adj[j]:
                if k<=j:continue
                ntri+=1
                dd=DB|DX|D[i]|D[j]|D[k];needed=MASK^1^dd
                if needed.bit_count()>8:continue
                passD+=1
                T=[XC,tiles[i],tiles[j],tiles[k]]
                for z in range(4):
                    # select which complement contains the root (extra zero).
                    R=T[z];A=[T[j]for j in range(4)if j!=z]
                    roots=[h for h in range(N)if h not in R and not(needed & ~sum(1<<(x^h)for x in R))]
                    if not roots:continue
                    rootpossible+=len(roots)
                    # s0=h, relative offset of opposite-pair sums delta common.
                    P=[sumset(R,a)for a in A];Q=[sumset(A[(j+1)%3],A[(j+2)%3])for j in range(3)]
                    Z=[sum(1<<x for x in a)for a in A]
                    for h in roots:
                        PP=[shift(p,h)|z for p,z in zip(P,Z)]
                        missing=[MASK^p for p in PP]
                        for d in range(N):
                            if any(m&~shift(q,d)for m,q in zip(missing,Q)):continue
                            print('SOLUTION',B,R,h,A,d,flush=True);return True,n,r,ntri,passD
    return False,n,r,ntri,passD
if __name__=='__main__':
    start=time.time();h=Counter();tot=[0]*4
    bs=generate();print('profiles',len(bs),flush=True)
    for i,(DB,B)in enumerate(bs.items()):
        s,*n=case(B,DB);h[str(s)]+=1
        for j,x in enumerate(n):tot[j]+=x
        print(i,s,n,'total',tot,'secs',round(time.time()-start,3),flush=True)
        if s:break
    print(h,flush=True)
