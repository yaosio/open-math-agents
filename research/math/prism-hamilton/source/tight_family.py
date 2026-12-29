"""Only near-minimal connector surplus, exact polynomial feasibility per cycle family."""
from mixed_core import even_cycles,planar,core,reconstruct
from signed_connector_packing import exact
from collections import Counter
import time,json

def near_tight(G,stats):
    n=1+max(max(e) for e in G);d=(n//2)%2;target=n//2-2+d
    C=[(b,c) for b,c in even_cycles(G,target+2) if len(c)-2<=target];C.sort(key=lambda x:-len(x[1]))
    def rec(at,used,left,chosen):
        if left==0:
            stats['families']+=1;D=core(G,chosen)
            if D is None:stats['pseudoforest_excluded']+=1;return None
            assert len(D[3])-2*(len(chosen)-1)==d
            W=exact(chosen,D[3])
            if W is None:stats['packing_excluded']+=1;return None
            reconstruct(G,chosen,W);return chosen,W
        for i in range(at,len(C)):
            b,c=C[i];w=len(c)-2
            if w<=left and not b&used:
                result=rec(i+1,used|b,left-w,chosen+[c])
                if result is not None:return result
        return None
    return rec(0,0,target,[])
if __name__=='__main__':
    t=time.monotonic();F=[]
    for n in (6,8,10,12,14,16,18):
        S=Counter()
        for G in planar(n):
            W=near_tight(G,S);S['graphs']+=1
            if W is None:S['failed']+=1;F.append((n,G))
        print(n,S,'seconds',time.monotonic()-t,flush=True)
    json.dump(F,open('prism-hamilton/notes/tight-family-failures.json','w'))
