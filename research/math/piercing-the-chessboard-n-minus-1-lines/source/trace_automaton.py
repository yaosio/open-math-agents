"""Build minimized layered DFA of central-intersecting positive shallow traces.
Words are clipped boundary floor states, not individual cells.
Transitions preserve exact affine geometry and all valid generic traces.
"""
from affine_traces import slope_chambers
import sys
from collections import defaultdict

def sequences(n):
    slopes=slope_chambers(n)
    seq=set()
    for lo,hi in zip(slopes,slopes[1:]):
        s=(lo+hi)/2; a,d=s.numerator,s.denominator
        events=sorted((d*k-a*i,i) for i in range(n+1) for k in range(n+1))
        f=[-1]*(n+1)
        for _,i in events:
            f[i]+=1
            # Intersects interior cell of central square iff some column
            # with both sides in [1,n-1] has endpoint row in [1,n-2].
            if any(1<=k<=n-2 for k in f[1:n]):
                seq.add(tuple(f))
    return seq

def minimize(words,n):
    # Each prefix state is identified with its exact suffix language,
    # represented recursively by its sorted labeled children.
    current={w:0 for w in words}
    sizes=[1]; edges=[]
    for i in range(n,-1,-1):
        children=defaultdict(dict)
        for prefix,v in current.items():
            children[prefix[:-1]][prefix[-1]]=v
        ids={}
        current={}
        for prefix,transitions in children.items():
            signature=tuple(sorted(transitions.items()))
            if signature not in ids: ids[signature]=len(ids)
            current[prefix]=ids[signature]
        sizes.append(len(ids))
        edges.append(sum(len(t) for t in ids))
    return sizes[::-1],edges[::-1]

for n in map(int,sys.argv[1:]):
    words=sequences(n)
    sizes,edges=minimize(words,n)
    print(n,'paths',len(words),'naive full paths x width',len(words)*(n+1),'trie',sum(len({w[:i] for w in words}) for i in range(n+2)),
          'DFA states',sum(sizes),'transitions',sum(edges),flush=True)
    print('layer sizes',sizes,flush=True)
