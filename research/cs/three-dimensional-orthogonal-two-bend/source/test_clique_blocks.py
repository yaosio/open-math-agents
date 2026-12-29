"""Independent deterministic mixed-clique controls for the constructive algorithm."""
from clique_block_construct import construct, test
from itertools import combinations
import random,time

def random_controls(trials=40):
    r=random.Random(782)
    t=time.monotonic();worst=0
    for trial in range(trials):
        n=0;es=[];pool=[]
        for j in range(r.randrange(1,10)):
            k=r.choice([6,6,7,7]);missing=k==7 and r.randrange(2)
            B=list(range(n,n+k));n+=k
            es.extend((a,b) for a,b in combinations(B,2) if not missing or (a,b)!=(B[0],B[1]))
            pool.extend([(j,v) for v in B] if k==6 else [(j,v) for v in B[:2]] if missing else [])
        r.shuffle(pool)
        while len(pool)>=2:
            a,u=pool.pop(); ix=next((i for i,(b,v) in enumerate(pool) if b!=a),None)
            if ix is None:break
            b,v=pool.pop(ix)
            if r.random()<.9:es.append((u,v))
        label=list(range(n));r.shuffle(label);es=[(label[u],label[v]) for u,v in es]
        construct(n,es);worst=max(worst,n)
    print(trials,'deterministic randomized mixed-block controls, largest',worst,'vertices; seconds',time.monotonic()-t)
if __name__=='__main__':
    test()
    random_controls()
