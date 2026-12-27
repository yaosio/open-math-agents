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
    out=set();stats=Counter()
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
                out.add(tuple(sorted(B)))
    print('generation',stats,'actual profiles',len(out),flush=True)
    return out

import json
from collections import Counter
out=[];H=Counter();totnodes=0
for B in sorted(generate()):
 D=dif(B);L=set();s,n,r=cover(B,[0],[x for x in range(1,128)if not(D>>x&1)],128,lambda T:L.add(can(T))or False,1000000)
 assert s is not None;totnodes+=n
 eligible=[T for T in L if sumset(X,T).bit_count()>=47]
 H[len(eligible)]+=1
 if eligible:out.append((B,eligible))
print('hist',H,'compatible',len(out),'nodes',totnodes)
with open('a50-rank7-rank4-profiles.in','w')as f:
 for B,C in out:print(*B,file=f)
json.dump(out,open('a50-rank7-rank4-profiles.json','w'))
