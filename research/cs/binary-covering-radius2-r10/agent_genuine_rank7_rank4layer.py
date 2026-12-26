from itertools import combinations,product
from collections import Counter
from agent_signed_fourplanes_r8_cover import cover,dif
from agent_signed_fourplanes_r7_cover import can,sumset,shift
import time
N=128;MASK=(1<<N)-1
# X periodic tetrahedron, basis p=8, a=1,b=2,c=4.
X=(0,1,2,4,8,9,10,12);DX=dif(X);XC=can(X)
g,h=[x for x in range(1,16)if not(DX>>x&1)]
assert g^h==8
L={0,g,h,g^h}
reps=sorted({min(x^y for y in L)for x in range(16)})
assert len(reps)==4
basis=[0,1,2,4];rem=[3,5,6,7]
def generate():
    out={};stats=Counter()
    for colors in [{0},{0,1},{0,1,2},{0,1,2,3},{0,1,2,4}]:
        ds=[h if i in colors else g for i in range(8)]
        # shifts of residual L-bit by changes in chosen basis endpoint.
        acts=[]
        for a in range(16):
            v=0
            for j,z in enumerate(rem):
                w=0
                for k,b in enumerate(basis):
                    if a>>k&1 and ((b!=0 and z&b)or(b==0 and z.bit_count()%2==0)):w^=ds[b]
                if w not in (0,ds[z]):v|=1<<j
            acts.append(v)
        es=sorted({min(x^a for a in acts)for x in range(16)})
        for ss in product(reps,repeat=4):
            # projected residual span must be full V/L for rank7.
            if len(set(ss)-{0})<2:continue
            for e in es:
                shifts=[0]*8
                for j,z in enumerate(rem):shifts[z]=ss[j]^((g^h^ds[z])if(e>>j&1)else 0)
                B=tuple((z<<4)|x for z in range(8)for x in (shifts[z],shifts[z]^ds[z]))
                DB=dif(B)
                # period can mix quotient layers; check all.
                if any(all((b^d)in B for b in B)for d in range(1,N)if DB>>d&1):continue
                stats[len(colors)]+=1
                out.setdefault(DB,B)
    print('generation',stats,'D profiles',len(out),flush=True)
    return out
def rank(T):
    S={0};t=T[0]
    for v in T:S|={x^v^t for x in S}
    return len(S).bit_length()-1
def case(B,DB,cap=1000000):
    C=[x for x in range(1,N)if not (DB>>x&1)and x not in L]
    tiles=set()
    def visit(T):
        # all other ranks3/4 already forced by previous exclusions.
        if rank(T)<=4 and sumset(T,X).bit_count()>=56:tiles.add(can(T))
        return False
    s,n,r=cover(B,[0],C,N,visit,cap)
    if s is None:return None,n,r,0,0
    tiles=sorted(tiles)
    D=[dif(t)for t in tiles];adj=[set()for _ in tiles]
    for i,j in combinations(range(len(tiles)),2):
        if sumset(tiles[i],tiles[j]).bit_count()>=56:adj[i].add(j);adj[j].add(i)
    ntri=passD=0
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
                    R=T[z];A=[T[j]for j in range(4)if j!=z]
                    roots=[h for h in range(N)if h not in R and not(needed&~sum(1<<(x^h)for x in R))]
                    if not roots:continue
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
    start=time.time();results=Counter();tot=[0]*4
    bs=generate()
    for i,(DB,B) in enumerate(bs.items()):
        s,*n=case(B,DB);results[str(s)]+=1
        for j,x in enumerate(n):tot[j]+=x
        print(i,s,n,'total',tot,'secs',round(time.time()-start,3),flush=True)
        if s:break
    print(results,flush=True)
