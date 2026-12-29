"""Find tiny exact weighted blowup obstructions to the two-clique criterion.
Not a search for a counterexample to Brandt's conjecture."""
import itertools, random, json, pathlib, time

def bits(x):
    while x:
        a=x&-x;yield a.bit_length()-1;x-=a

def maximal_triangle_free(n,rng):
    R=[0]*n; E=list(itertools.combinations(range(n),2));rng.shuffle(E)
    for i,j in E:
        if not R[i]&R[j]:R[i]|=1<<j;R[j]|=1<<i
    return R

def color3(R):
    n=len(R); col=[-1]*n
    def dfs(left):
        if not left:return col[:]
        u=max(bits(left),key=lambda v:(len({col[x] for x in bits(R[v]) if col[x]>=0}),R[v].bit_count()))
        used={col[x] for x in bits(R[u]) if col[x]>=0}
        for c in range(3):
            if c not in used:
                col[u]=c;r=dfs(left^(1<<u))
                if r:return r
        col[u]=-1;return None
    return dfs((1<<n)-1)

def maxinds(R):
    n=len(R);full=(1<<n)-1;adj=[full^(1<<i)^R[i] for i in range(n)];ans=[]
    def bk(S,P,X):
        if not (P|X):ans.append(S);return
        p=max(bits(P|X),key=lambda i:(P&adj[i]).bit_count())
        for i in list(bits(P&~adj[p])):
            bi=1<<i;bk(S|bi,P&adj[i],X&adj[i]);P&=~bi;X|=bi
    bk(0,full,0);return ans

def check(R,I,w):
    N=sum(w)
    def mass(x):return sum(w[i] for i in bits(x))
    alpha=max(map(mass,I))
    if 100*alpha>=49*N:return None
    ds=[mass(x) for x in R]
    if 100*max(ds)<=N or 3*min(ds)>N:return None
    # Try every maximal-independent pair. This suffices by upward closure.
    best=-1;bestpair=None
    for l,r in itertools.combinations_with_replacement(I,2):
        if 2*mass(l|r)>=N:
            t=mass(l&r)
            if t>best:best=t;bestpair=(l,r)
    if 8*best<N:
        return {'nbase':len(R),'R':R,'w':w,'alpha':alpha,'degrees':ds,'maximal_ind_sets':I,'best_overlap':best,'best_pair':bestpair,'N':N}
    return False

def main():
    rng=random.Random(301);good=0;test=0;seen=0;t=time.monotonic()
    for n in range(8,25):
        for j in range(100):
            R=maximal_triangle_free(n,rng);cls=color3(R)
            if cls is None:continue
            seen+=1;I=maxinds(R)
            for s in range(10):
                w=[1]*n if s==0 else [rng.randrange(1,11) for _ in range(n)]
                a=check(R,I,w)
                if a is None:continue
                test+=1
                if a:
                    a['coloring']=cls
                    p=pathlib.Path(__file__).parent.parent/'host-pair-obstruction.json'
                    p.write_text(json.dumps(a,indent=2))
                    print('FOUND',a,'tested',test,'seconds',time.monotonic()-t,flush=True);return
                good+=1
        print('base n',n,'3-colorable',seen,'qualifying',test,'success',good,flush=True)
    print('did not find obstruction',time.monotonic()-t)
if __name__=='__main__':main()
