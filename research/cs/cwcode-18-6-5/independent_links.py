"""Independent exact replay of all central-link completions in shuffled order.
Construct candidate blocks as frozensets, adjacency by intersections, branch with
separate independent-color-cover bound; enumerate every clique and compare sets.
"""
import json,itertools,random,time
from canonical_star import cases
for idx,(kind,rs,(z,fix)) in enumerate(cases()):
    rng=random.Random(idx+20261224);F=[{i for i in range(18)if b>>i&1} for b in fix]
    c=[frozenset(s) | {16} for s in itertools.combinations([i for i in range(18)if i not in (16,17,z)],4)];c=[s for s in c if all(len(s&t)<=2 for t in F)];rng.shuffle(c)
    masks=[sum(1<<i for i in s) for s in c];adj=[sum(1<<j for j,t in enumerate(c)if i!=j and len(s&t)<=2)for i,s in enumerate(c)]
    target=20-len(fix);found=set();nodes=0;t0=time.monotonic()
    # Independent greedy coloring of the induced compatibility graph.
    def search(P,path):
        global nodes
        nodes+=1;need=target-len(path)
        if need==0:found.add(tuple(sorted(fix+[masks[i]for i in path])));return
        if P.bit_count()<need:return
        # Use a cheap greedy graph coloring to obtain candidate ordering.
        L=[];bound=[];uncolored=P;col=0
        while uncolored:
            col+=1;available=uncolored
            while available:
                i=available.bit_length()-1;bit=1<<i;available &= ~bit;uncolored &= ~bit;available &= ~adj[i];L.append(i);bound.append(col)
        while L:
            i=L.pop();col=bound.pop()
            if col<need:break
            search(P&adj[i],path+[i]);P&=~(1<<i)
    search((1<<len(c))-1,[])
    previous={tuple(json.loads(l))for l in open(f'link-completions-{idx}.jsonl')};assert found==previous
    print(json.dumps(dict(case=idx,independent_nodes=nodes,exact_completions=len(found),seconds=time.monotonic()-t0,match=True)),flush=True)
