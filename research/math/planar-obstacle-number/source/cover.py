"""Exact minimum face-cover solver on incidence masks; no geometry assumptions."""
from functools import lru_cache

def bits(x):
    while x:
        v=x&-x;x-=v;yield v.bit_length()-1

def minimum_cover(inc):
    # For each nonedge use one of the faces it meets.
    rows=list(dict.fromkeys(sum(1<<f for f in v) for v in inc.values()))
    assert all(rows)
    faces=set(f for x in rows for f in bits(x))
    # Dominated rows: a stronger row implies a larger one.
    rows=sorted(rows,key=int.bit_count)
    kept=[]
    for row in rows:
        if not any((q&row)==q for q in kept):kept.append(row)
    rows=kept
    covers={f:sum(1<<i for i,row in enumerate(rows) if (row>>f)&1) for f in faces}
    # Duplicate/dominated faces, kept with representative labels.
    cands=sorted(covers,key=lambda f:covers[f].bit_count(),reverse=True)
    kept=[]
    for f in cands:
        if covers[f] and not any(covers[f]&covers[q]==covers[f] for q in kept):kept.append(f)
    covers={f:covers[f] for f in kept}
    available=sum(1<<f for f in covers)
    rows=[row&available for row in rows];assert all(rows)
    byrow=[list(bits(x)) for x in rows]
    def greedy(mask):
        ans=[]
        while mask:
            f=max(covers,key=lambda f:(covers[f]&mask).bit_count());ans.append(f);mask&=~covers[f]
        return tuple(ans)
    def packing(mask):
        occupied=0;k=0
        for i in bits(mask):
            if not (occupied&rows[i]):occupied|=rows[i];k+=1
        return k
    @lru_cache(None)
    def solve(mask):
        if not mask:return ()
        # Greedy disjoint-row packing is a valid lower bound.
        best=greedy(mask)
        if packing(mask)==len(best):return best
        i=min(bits(mask),key=lambda i:len(byrow[i]))
        for f in sorted(byrow[i],key=lambda f:(covers[f]&mask).bit_count(),reverse=True):
            rem=mask&~covers[f]
            if 1+packing(rem)>=len(best):continue
            alt=(f,)+solve(rem)
            if len(alt)<len(best):best=alt
        return best
    sol=solve((1<<len(rows))-1)
    assert all(set(sol)&set(v) for v in inc.values())
    return sol,{'rows':len(rows),'faces':len(covers),'states':solve.cache_info().currsize}
