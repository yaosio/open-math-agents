"""Test possible sufficient chain theorem for chessboard lower bound.
For any k ascending strips, seek increasing strict chain of n-k-1 uncovered
centres. If valid this would prove n-1 against remaining descending lines.
Uses exact traces and bit-parallel LCS; a negative result is a genuine
counterexample to the proposed sufficient lemma, not to Keller.
"""
import random,itertools,time,sys
from affine_traces import traces

def ascending(mask,n):
    # columns with occupied rows must be ordered, and may share a row
    # or stay constant within a column.
    prev=-1
    for x in range(n):
        ys=[y for y in range(n) if mask>>(y*n+x)&1]
        if ys and ys[0]<prev:return False
        if ys:prev=ys[-1]
    return True

def chainlen(mask,n):
    # strict increase in both coordinates; bit-parallel LCS over allowed cells
    s=0; rowmask=(1<<n)-1
    for y in range(n):
        a=((mask>>(y*n))&rowmask)|s
        b=(s<<1)|1
        s=a&~(a-b)
    return s.bit_count()

def explicit_chain(mask,n):
    d=[[0]*(n+1) for _ in range(n+1)]
    for y in range(1,n+1):
        for x in range(1,n+1):
            d[y][x]=max(d[y-1][x],d[y][x-1],d[y-1][x-1]+(mask>>((y-1)*n+x-1)&1))
    return d[n][n]

def run(n):
    F=sorted(m for m in traces(n)[0] if ascending(m,n))
    # retain inclusion-maximal traces only, valid monotone optimization
    F=sorted(F,key=int.bit_count,reverse=True)
    G=[]
    for m in F:
        if not any((m&~q)==0 for q in G):G.append(m)
    full=(1<<(n*n))-1
    print('n',n,'all',len(F),'maximal',len(G),flush=True)
    worst={}
    rng=random.Random(n)
    for k in range(1,min(n-2,5)+1):
        t=time.monotonic();best=n;arg=None;cnt=0
        pool=itertools.combinations(G,k) if k<=2 and n<=12 else (rng.sample(G,k) for _ in range(100000))
        for C in pool:
            U=0
            for m in C:U|=m
            L=chainlen(full^U,n);cnt+=1
            if L<best:
                best=L;arg=C
                if L<n-k-1:
                    assert explicit_chain(full^U,n)==L
                    print('COUNTEREXAMPLE k',k,'L',L,'required',n-k-1,'mask',arg,flush=True)
                    print('grid:')
                    for y in range(n-1,-1,-1):
                        print(''.join('X' if U>>(y*n+x)&1 else '.' for x in range(n)))
                    return
        print('k',k,'minimum',best,'target',n-k-1,'tests',cnt,'s',round(time.monotonic()-t,3),flush=True)
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):run(n)

# Certificates stronger than chain length: critical same-rank points that
# can swap in a p-chain have forced equal colors.
def rank_forcing(mask,n,p):
    """Uncovered mask; p opposite-sign color classes. Return obstruction or None.
    None does not establish existence. Every union is justified by two
    maximum chains differing in a single vertex.
    """
    P=[(x,y) for y in range(n) for x in range(n) if mask>>(y*n+x)&1]
    pref=[[0]*(n+1) for _ in range(n+1)]
    suff=[[0]*(n+1) for _ in range(n+1)]
    rank={};height={}
    for y in range(n):
        for x in range(n):
            ok=mask>>(y*n+x)&1
            if ok:rank[x,y]=pref[y][x]+1
            pref[y+1][x+1]=max(pref[y][x+1],pref[y+1][x],pref[y][x]+ok)
    if pref[n][n]>p:return ('chain',pref[n][n])
    if pref[n][n]<p:return None
    for y in range(n-1,-1,-1):
        for x in range(n-1,-1,-1):
            ok=mask>>(y*n+x)&1
            if ok:height[x,y]=suff[y+1][x+1]+1
            suff[y][x]=max(suff[y+1][x],suff[y][x+1],suff[y+1][x+1]+ok)
    ranks=[[] for _ in range(p+1)]
    for x in P:
        if rank[x]+height[x]-1==p:ranks[rank[x]].append(x)
    from integer_transversal import solve,verify
    for r in range(1,p+1):
        V=ranks[r];parent=list(range(len(V)))
        def root(i):
            while parent[i]!=i:
                parent[i]=parent[parent[i]];i=parent[i]
            return i
        for i,j in itertools.combinations(range(len(V)),2):
            a,b=V[i],V[j]
            # Common prefix strictly below BOTH and suffix above BOTH.
            if pref[min(a[1],b[1])][min(a[0],b[0])] >= r-1 and suff[max(a[1],b[1])+1][max(a[0],b[0])+1] >= p-r:
                parent[root(i)]=root(j)
        comps={}
        for i,x in enumerate(V):comps.setdefault(root(i),[]).append(x)
        for C in comps.values():
            ans=solve(C)
            if not verify(C,ans):return ('forced',r,ans,tuple(C))
    return None

def run_forced(n,k=2):
    F=sorted((m for m in traces(n)[0] if ascending(m,n)),key=int.bit_count,reverse=True)
    G=[]
    for m in F:
        if not any((m&~q)==0 for q in G):G.append(m)
    full=(1<<(n*n))-1
    p=n-k-2;counts={};examples={};start=time.monotonic()
    for C in itertools.combinations(G,k):
        U=0
        for m in C:U|=m
        L=chainlen(full^U,n)
        if L>p:typ='chain'
        else:
            ans=rank_forcing(full^U,n,p)
            typ=ans[0] if ans else 'open'
            if typ not in examples:examples[typ]=(C,ans)
        counts[typ]=counts.get(typ,0)+1
    print('forced n',n,'k',k,'traces',len(G),counts,'seconds',round(time.monotonic()-start,3),flush=True)
    for typ,x in examples.items():print(typ,x,flush=True)
