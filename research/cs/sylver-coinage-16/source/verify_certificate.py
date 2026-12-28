"""Verifier of finite game certificate; independent of the solver and of the
Apéry shortest-path/binary-shift method. A direct bounded dynamic coin-sum
check establishes the root, and direct addition of all multiples constructs
each child. For P verify EVERY safe legal move; for N verify one losing child.
All certificate references go to strictly fewer remaining gaps."""
import json,sys,time
from math import gcd

def root_gaps(G):
    assert gcd(*G)==1 and min(G)>1
    # Find a contiguous run of min(G) representable numbers: after that
    # all larger numbers follow by repeatedly adding the smallest generator.
    good=[True];streak=1;k=1
    while streak<min(G):
        a=any(g<=k and good[k-g] for g in G)
        good.append(a);streak=streak+1 if a else 0;k+=1
    return sum(1<<i for i,x in enumerate(good) if not x)

def legal_moves(G):
    return [i for i in range(2,G.bit_length()) if G>>i&1]

def direct_child(G,n):
    F=G.bit_length()-1;out=0
    for i in range(1,F+1):
        if G>>i&1:
            # gap i survives iff i-k*n is not in the old semigroup for
            # every k>=1 (zero is always representable).
            if all(G>>(i-j*n)&1 for j in range(1,i//n+1)):
                out|=1<<i
    return out

def verify(path):
    t=time.monotonic();C=json.load(open(path));D={};p=n=edges=0
    for h,r in C['rows']:
        G=int(h,16);assert G not in D and not G&1 and G&2
        if r==0:
            p+=1
            for m in legal_moves(G):
                H=direct_child(G,m);assert H in D and D[H]>0
                edges+=1
        else:
            n+=1
            assert r in legal_moves(G)
            H=direct_child(G,r);assert H in D and D[H]==0
            edges+=1
        D[G]=r
    for R in C['roots']:
        G=root_gaps(R['generators']);assert G==int(R['mask'],16) and D[G]==0
        print('P independently verified:',R['generators'],'F=',G.bit_length()-1)
    print('Verified',len(D),'states (P',p,'N',n,')',edges,'edges,',round(time.monotonic()-t,3),'s')
if __name__=='__main__':verify(sys.argv[1])
