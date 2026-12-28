"""Exact 3-pole boundary signatures; trits encode local vertices consumed by a crossing P3."""
import itertools, functools, subprocess, pathlib, collections, json
GEN='./toolchain/nauty/nauty2_9_3/geng'
STATES=list(itertools.product(range(3),repeat=3))
def decode(s):
    s=s.strip()
    if s.startswith(b'>>graph6<<'):s=s[10:]
    n=s[0]-63; assert n<63
    bits=[(c-63)>>i&1 for c in s[1:] for i in range(5,-1,-1)]
    adj=[0]*n
    for b,(j,i) in zip(bits,((j,i) for i in range(n) for j in range(i))):
        if b:adj[i]|=1<<j;adj[j]|=1<<i
    return adj
def is3conn(adj):
    n=len(adj);full=(1<<n)-1
    for i,j in itertools.combinations(range(n),2):
        rem=full^(1<<i)^(1<<j); reached=rem&-rem;front=reached
        while front:
            bit=front&-front;front^=bit
            new=adj[bit.bit_length()-1]&rem&~reached
            front|=new;reached|=new
        if reached!=rem:return False
    return True
def signature(adj,v):
    n=len(adj);full=((1<<n)-1)^(1<<v);ports=[i for i in range(n) if adj[v]>>i&1];assert len(ports)==3
    paths=[set() for _ in adj]
    for j in range(n):
        if j==v:continue
        for i,k in itertools.combinations([i for i in range(n) if adj[j]>>i&1 and i!=v],2):
            p=(1<<i)|(1<<j)|(1<<k)
            for z in (i,j,k):paths[z].add(p)
    @functools.lru_cache(None)
    def cover(mask):
        if not mask:return True
        choices=None
        t=mask
        while t:
            bit=t&-t;t^=bit
            q=[p for p in paths[bit.bit_length()-1] if mask&p==p]
            if not q:return False
            if choices is None or len(q)<len(choices):choices=q
            if len(q)==1:break
        return any(cover(mask^p) for p in choices)
    def test(s):
        m=full;cent=[]
        for i,t in zip(ports,s):
            if t:m^=1<<i
            if t==2:cent.append(i)
        def rec(j,mm):
            if j==len(cent):return cover(mm)
            a=adj[cent[j]]&mm
            while a:
                bit=a&-a;a^=bit
                if rec(j+1,mm^bit):return True
            return False
        return rec(0,m)
    return frozenset(s for s in STATES if sum(s)%3==(n-1)%3 and test(s))
def permute(s,p):return tuple(s[i] for i in p)
def canon(sig):return min(tuple(sorted(permute(s,p) for s in sig)) for p in itertools.permutations(range(3)))
def main():
    import sys
    maxn=int(sys.argv[1]) if len(sys.argv)>1 else 14
    records={}
    for n in range(4,maxn+1,2):
        count=0;hist=collections.Counter()
        for g in subprocess.check_output([GEN,'-q','-c','-d3','-D3',str(n)]).splitlines():
            a=decode(g)
            if not is3conn(a):continue
            count+=1
            for v in range(n):
                sig=canon(signature(a,v));hist[sig]+=1
                records.setdefault(sig,(n,g.decode(),v))
        print(n,'graphs',count,'signatures',len(hist), 'total signatures',len(records),flush=True)
        for s,num in sorted(hist.items()):print(' ',list(map(lambda t:''.join(map(str,t)),s)),num,flush=True)
    pathlib.Path('p3/results/testers.json').write_text(json.dumps([{'n':n,'g6':g,'v':v,'sig':[''.join(map(str,t)) for t in s]} for s,(n,g,v) in records.items()],indent=2))
if __name__=='__main__':main()
