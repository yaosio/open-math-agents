import json,sys,time,random,math
from db_cycle_cutsets_dp import *
if __name__=='__main__':
    k=int(sys.argv[1]);n=int(sys.argv[2]);w=json.load(open(sys.argv[3]));R=int(sys.argv[4]);lim=int(sys.argv[5]);H=k**(n-1)
    t=time.perf_counter();X=masks(w,k,n);M=minimal(x for A in X.values()for x in A)
    S=[sum(1<<j for j,x in enumerate(M)if x>>h&1)for h in range(H)];full=(1<<len(M))-1
    rng=random.Random(4070);out=set();tries=0
    while len(out)<lim and tries<100*lim:
        tries+=1;cov=0;selected=set()
        for _ in range(R):
            if cov==full:break
            j=min((j for j in range(len(M))if not(cov>>j&1)),key=lambda j:M[j].bit_count())
            options=[i for i in range(H)if M[j]>>i&1 and i not in selected]
            if not options:break
            # Random preference for covering many still-unmet requirements.
            weights=[1+((S[i]&~cov).bit_count())**2 for i in options]
            i=rng.choices(options,weights=weights,k=1)[0]
            selected.add(i);cov|=S[i]
        if cov==full:
            selected.update(rng.sample([i for i in range(H)if i not in selected],R-len(selected)))
            out.add(tuple(sorted(selected)))
    print('sample',len(out),'tries',tries,'time',round(time.perf_counter()-t,3),flush=True)
    json.dump(sorted(out),open(f'db-cycle-cutsets-{n}-{k}-{R}.json','w'))
