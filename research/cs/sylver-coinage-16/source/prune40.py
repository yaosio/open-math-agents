"""Exact semigroup-coordinate and prior-P lookup pruning for reply 40.
Published/search-only P nodes are distinguished; this is discovery, not a
proof of the opening's outcome."""
from math import gcd
from heapq import heappush,heappop
from functools import lru_cache
from pathlib import Path
import re,json

@lru_cache(None)
def apery(G):
    # Residue shortest paths modulo smallest generator. INF for unreached
    # residues in infinite-complement positions.
    m=min(G);D=[10**20]*m;D[0]=0;Q=[(0,0)]
    while Q:
        d,r=heappop(Q)
        if d!=D[r]:continue
        for g in G:
            j=(r+g)%m
            if d+g<D[j]:D[j]=d+g;heappush(Q,(d+g,j))
    return tuple(D)
def mem(G,n):
    if not G:return n==0
    return apery(tuple(G))[n%min(G)]<=n
def minimal(G):
    H=[]
    for n in sorted(set(G)):
        if not mem(tuple(H),n):H.append(n)
    return tuple(H)
def genus(G):
    D=apery(G);m=min(G)
    if max(D)>=10**20:return None
    return sum((d-r)//m for r,d in enumerate(D))
def frob(G):
    D=apery(G)
    if max(D)>=10**20:return None
    return max(D)-min(G)
def symmetric(G):
    f=frob(G)
    return f is not None and 2*genus(G)==f+1
def odd_obligations(G):
    assert gcd(*G)==2
    H=minimal(tuple(x//2 for x in G));assert symmetric(H)
    return [n for n in range(3,frob(H)+1,2) if not mem(H,n)]
def finite_odd_candidates(G):
    # Short root: all odd n in normalized S are excluded via Quiet End.
    # All others with an ender child are excluded via the ender theorem.
    raw=odd_obligations(G)
    return sorted((n for n in raw if not symmetric(minimal(G+(n,)))),
                  key=lambda n:(genus(minimal(G+(n,))),n))
def published_nodes():
    text=Path('sylver/prior/ppos.html').read_text()
    p={minimal(tuple(map(int,h.split(',')))) for h in re.findall(r'\{(\d+(?:,\d+)+)\}',text)}
    # Explicit external verified P positions from campaign README.
    p.update(minimal(x) for x in [(16,38,56,60),(16,28,38,40),(16,30,56),(16,30,40,44),(16,23,36),(16,26,62,98),(16,26,88),(16,28,58),(16,20,34)])
    return p
def search_only_nodes():
    p=set()
    for l in Path('sylver/prior/periodicity_x.cache').read_text().splitlines():
        parts=l.split()
        if len(parts)!=2 or parts[1]!='1':continue
        try:g=tuple(map(int,parts[0].split(',')))
        except ValueError:continue
        # Only use if contains base. Otherwise cannot yield an edge.
        if min(g)>16:continue
        if mem(g,16) and mem(g,40):p.add(minimal(g))
    return p
def index_replies(base,positions):
    witnesses={};one=[]
    for Q in positions:
        if not all(mem(Q,n) for n in base):continue
        missing=tuple(g for g in Q if not mem(base,g))
        # Necessary and sufficient for equality of generated semigroups:
        # Q contains base, and every irreducible generator not in base must
        # be named explicitly. Two missing means precisely the two replies.
        if len(missing)==1:
            assert minimal(base+missing)==Q
            one.append((missing[0],Q))
        if len(missing)==2:
            assert minimal(base+missing)==Q
            a,b=missing
            assert not mem(minimal(base+(a,)),b)
            assert not mem(minimal(base+(b,)),a)
            for x,y in [(a,b),(b,a)]:witnesses.setdefault(x,[]).append((y,Q))
    return witnesses,one

def main():
    base=(16,40);pub=published_nodes();cache=search_only_nodes()
    wp,op=index_replies(base,pub);wc,oc=index_replies(base,cache)
    print('published node count',len(pub),'cache-only compatible P nodes',len(cache))
    print('one-move answers published',op,'search-only',oc)
    print('published P two-move elimination:',sorted(wp))
    print('search-only P two-move elimination:',sorted(set(wc)-set(wp)))
    result=[]
    for n in range(2,202,2):
        if mem(base,n):continue
        if n in wp or n in wc:continue
        G=minimal(base+(n,))
        if gcd(*G)!=2:continue
        H=minimal(tuple(x//2 for x in G))
        if not symmetric(H) or frob(H)<1:continue
        raw=odd_obligations(G)
        test=finite_odd_candidates(G)
        result.append({'reply':n,'generators':G,'normalized_frob':frob(H),
                       'odd_obligations':len(raw),'nonender_odd':test,
                       'even_obligations':genus(H)})
    print('retained g=2 symmetric candidates',len(result),'total odd obligations',sum(x['odd_obligations'] for x in result),'nonquiet odd',sum(len(x['nonender_odd']) for x in result))
    for x in result[:20]:print(x)
    Path('sylver/notes/prune40.json').write_text(json.dumps({'published':wp,'search_only':wc,'one_move_pub':op,'one_move_search':oc,'candidates':result},indent=2))
if __name__=='__main__':main()
