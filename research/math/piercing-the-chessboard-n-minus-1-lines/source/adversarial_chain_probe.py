"""Seek counterexamples to the sufficient rank-forcing lemma, not a cover.
Greedy exact chain-capacity minimization over actual ascending traces,
then local replacements. All results are diagnostics only.
"""
import random,time,itertools,sys
from affine_traces import traces
from monotone_chain_obstruction import ascending,chainlen,rank_forcing

def run(n,k,restarts=20):
    rng=random.Random(n*100+k);full=(1<<(n*n))-1;p=n-k-2
    F=[m for m in traces(n)[0] if ascending(m,n)]
    F=sorted(F,key=int.bit_count,reverse=True)
    G=[]
    for m in F:
        if not any(m&~q==0 for q in G):G.append(m)
    print('n,k',n,k,'traces',len(G),'target height',p,flush=True)
    def score(U):
        X=full^U;h=chainlen(X,n)
        return (h,-U.bit_count())
    st=time.monotonic();best=None
    for it in range(restarts):
        # Start greedy with randomized trace-choice tie break.
        U=0;chosen=[]
        for j in range(k):
            vals=sorted((score(U|m),rng.random(),i) for i,m in enumerate(G))
            target=vals[0][0][0]
            cand=[q for q in vals[:max(20,min(200,len(vals)))] if q[0][0]==target]
            _,_,a=rng.choice(cand);chosen.append(a);U|=G[a]
        for sweep in range(3):
            improved=False
            for j in rng.sample(range(k),k):
                V=0
                for a in chosen[:j]+chosen[j+1:]:V|=G[a]
                a=min(range(len(G)),key=lambda a:score(V|G[a]))
                if score(V|G[a])<score(U):
                    chosen[j]=a;U=V|G[a];improved=True
            if not improved:break
        h=chainlen(full^U,n);rf=rank_forcing(full^U,n,p) if h<=p else None
        if best is None or h<best:
            best=h;print('best',h,'rank test',rf[0] if rf else None,'it',it,'seconds',round(time.monotonic()-st,2),flush=True)
        if h<=p and rf is None:
            print('RANK-TEST SURVIVOR actual traces',n,k,[G[a] for a in chosen], 'height',h,'target',p,flush=True)
            return
    print('no rank-test survivor in probe',best,flush=True)
if __name__=='__main__':
    n,k=map(int,sys.argv[1:3]);run(n,k,int(sys.argv[3]) if len(sys.argv)>3 else 20)
