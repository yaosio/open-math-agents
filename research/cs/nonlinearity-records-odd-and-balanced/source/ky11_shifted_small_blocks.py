#!/usr/bin/env python3
"""One unchanged even KY9 block + three independently shifted odd blocks.
Each odd block differs from a published seed in one or three truth bits.
Exact, standard-library-only exclusion; covers arbitrary spatial translations
and complements as well because first pruning uses only Walsh magnitudes.
"""
from itertools import combinations_with_replacement
from ky11_odd_flip_certificate import SEEDS,ch

F=(1<<512)-1

def seed_data(h):
    f=[1-2*int(bit) for bit in f"{int(h,16):0512b}"]
    W=[sum(f[x]*ch(u,x) for x in range(512)) for u in range(512)]
    peaks=[u for u in range(512) if abs(W[u])==28]
    assert len(peaks)==210 and max(map(abs,W))==28
    B=[sum(1<<u for u in peaks if f[x]*ch(u,x)*(1 if W[u]>0 else -1)<0)
       for x in range(512)]
    inv={u:sum(1<<x for x in range(512) if B[x]>>u&1) for u in peaks}
    return f,W,peaks,B,inv

def check():
    data=[seed_data(h) for h in SEEDS]
    expected_one_min=[[12,20,17],[14,18,18],[15,19,16]]
    all_pool=[]
    for i,(_,W0,P,_,_) in enumerate(data):
        pool=[]
        for j,(f,W,_,B,inv) in enumerate(data):
            one_min=210;count=0;edges=0;shifts=0
            for a in range(512):
                # Odd frequency w corresponds to reference frequency w^a.
                # At all intersecting old peaks, the modified odd magnitude
                # must be <=26, since the even reference magnitude is 28.
                pm=sum(1<<(u^a) for u in P)
                one_min=min(one_min,min((b&pm).bit_count() for b in B))
                rows=[]
                for x,bb in enumerate(B):
                    bits=bb&pm;forbidden=1<<x
                    while bits:
                        z=bits&-bits;bits-=z
                        forbidden|=inv[z.bit_length()-1]
                    # Edge x<y iff their bad sets are disjoint on J.
                    rows.append(F&~forbidden&~((1<<(x+1))-1))
                c=0
                for x,n in enumerate(rows):
                    edges+=n.bit_count()
                    while n:
                        bit=n&-n;n-=bit;y=bit.bit_length()-1
                        zz=n&rows[y]
                        while zz:
                            bit=zz&-zz;zz-=bit;z=bit.bit_length()-1
                            c+=1
                            # Verify full spectrum, not just old peak intersections.
                            flips=(x,y,z)
                            A=[abs(W[u^a]-2*sum(f[t]*ch(u^a,t) for t in flips))
                               for u in range(512)]
                            if all(A[u]+abs(W0[u])<=54 for u in range(512)):
                                pool.append((j,a,flips,A))
                if c:shifts+=1;count+=c
            assert one_min==expected_one_min[i][j]
            assert one_min>0
            assert count==(4 if i==j and i in (0,2) else 0)
            print(f"even {i+1} odd {j+1}: one-flip min violations={one_min}; "
                  f"edges={edges}; shifts with triangles={shifts}; triples={count}",
                  flush=True)
        assert len(pool)==(4 if i in (0,2) else 0)
        for (j,a,x,A),(k,b,y,C) in combinations_with_replacement(pool,2):
            bad=sum(A[u]+C[u]>54 for u in range(512))
            assert bad==66
            print(f"  odd pair {x}, {y}: incompatible at {bad} frequencies")
        all_pool.extend(pool)
    assert len(all_pool)==8
    print("PASS: no compatible triple of odd small-modified blocks.")

if __name__=="__main__":
    check()
