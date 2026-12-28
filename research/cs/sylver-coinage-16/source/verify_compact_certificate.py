"""Only P masks are trusted as candidate proof data. Search for a
reciprocal two-move witness by a fast bitset closure; then use independent
direct all-multiples arithmetic to verify chosen edges. No external game
solver or numerical bound on legal moves is used."""
from verify_certificate import root_gaps
from functools import lru_cache

@lru_cache(maxsize=300000)
def legal_moves(G):
    return tuple(i for i in range(2,G.bit_length()) if G>>i&1)

@lru_cache(maxsize=500000)
def direct_child(G,n):
    # Independent linear residue scan: a value i belongs to S+<n> iff
    # some old semigroup value <=i in the same residue class mod n exists.
    seen=1
    out=0
    for i in range(1,G.bit_length()):
        r=1<<(i%n)
        if not (G>>i&1):seen|=r
        elif not (seen&r):out|=1<<i
    return out
import json,sys,time

def fast_child(G,n):
    full=(1<<G.bit_length())-1
    s=full^G
    while n<G.bit_length():s|=(s<<n)&full;n*=2
    return full^s

def cmp(G,t):
    H=fast_child(G,t)
    if H.bit_length()-1>t:return False
    return all(not (fast_child(G,u)>>t&1) for u in legal_moves(H))

@lru_cache(maxsize=300000)
def theorem_witness(G):
    F=G.bit_length()-1
    if F<=1:return None
    if G.bit_count()==F//2+1:return F
    for t in legal_moves(G)[:3]:
        if cmp(G,t):return t
    return None

def verify(path):
    import gzip
    start=time.monotonic()
    with (gzip.open(path,'rt') if str(path).endswith('.gz') else open(path)) as f:C=json.load(f)
    P=set();pcount=tcount=lookups=0
    for h in C['P']:
        G=int(h,16);assert G not in P and not G&1 and G&2
        todo=set(legal_moves(G))
        children={m:fast_child(G,m) for m in todo}
        for m,H in children.items():
            t=theorem_witness(H)
            if t is not None:
                assert H==direct_child(G,m) and t in legal_moves(H)
                HH=direct_child(H,t)
                assert all(not (direct_child(H,u)>>t&1) for u in legal_moves(HH))
                todo.discard(m);tcount+=1
        while todo:
            m=min(todo);H=children[m];r=None
            for u in legal_moves(H):
                if u not in children:continue
                lookups+=1
                if fast_child(H,u) in P and fast_child(children[u],m) in P and children[u]>>m&1:
                    r=u;break
            assert r is not None,(hex(G),m)
            # Verify exact reciprocity and identical P child independently.
            H=direct_child(G,m);K=direct_child(G,r)
            assert r in legal_moves(H) and m in legal_moves(K)
            L=direct_child(H,r)
            assert L==direct_child(K,m) and L in P
            todo.discard(m);todo.discard(r);pcount+=1
        P.add(G)
    for R in C['roots']:
        G=root_gaps(R['generators']);assert G==int(R['mask'],16) and G in P
        print('P independently verified:',R['generators'],'F=',G.bit_length()-1)
    print(f'Verified {len(P)} P nodes, {pcount} reciprocal pairs, {tcount} theorem children, {lookups} witness lookups, {time.monotonic()-start:.3f} s')
    print('direct closure cache',direct_child.cache_info(),'theorem cache',theorem_witness.cache_info())
if __name__=='__main__':verify(sys.argv[1])
