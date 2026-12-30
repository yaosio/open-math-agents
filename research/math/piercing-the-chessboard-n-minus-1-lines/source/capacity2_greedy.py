"""Fast global packing separator: union bit masks of descending traces
containing any candidate pair. Every greedy result is verified directly
by the exact pair/determinant oracle. This is not an exhaustive method.
"""
import itertools,random,time,sys,ast,re
from affine_traces import traces
from monotone_chain_obstruction import ascending,chainlen
from residual_packing import verify_two, residual
def prep(n):
    N=n*n; F=[]
    for m in traces(n)[0]:
        if ascending(m,n):
            z=sum(1<<((n-1-y)*n+x) for y in range(n) for x in range(n) if m>>(y*n+x)&1)
            F.append(z)
    F=sorted(set(F),key=int.bit_count,reverse=True)
    G=[]
    for m in F:
        if not any(m&~q==0 for q in G):G.append(m)
    D=[[0]*N for _ in range(N)]
    for m in G:
        L=[i for i in range(N) if m>>i&1]
        for i,j in itertools.combinations(L,2):D[i][j]|=m;D[j][i]|=m
    return D
def bits(m):
    while m:
        b=m&-m;m-=b;yield b.bit_length()-1
def extend(D,U,P,rng,mode=0):
    Q=U
    for i in P:Q&=~(1<<i)
    for i,j in itertools.combinations(P,2):
        # If seed invalid, refuse.
        assert not any(D[i][j]>>q&1 for q in P if q not in (i,j))
        Q&=~D[i][j]
    while Q:
        L=list(bits(Q))
        if mode==0:
            j=min(L,key=lambda j:(sum((D[i][j]&Q).bit_count() for i in P),rng.random()))
        elif mode==1:
            j=min(L,key=lambda j:(sum((D[i][j]&Q).bit_count() for i in P)+rng.randrange(10),rng.random()))
        else:j=rng.choice(L)
        for i in P:Q&=~D[i][j]
        Q&=~(1<<j);P.append(j)
    return P
def find(D,U,n,goal,seconds):
    start=time.monotonic(); rng=random.Random(U&0xffffffff);best=[];it=0
    while time.monotonic()-start<seconds:
        if it%5==0 or not best:P=[]
        else:P=rng.sample(best,max(0,len(best)-rng.randint(1,max(2,len(best)//2))))
        P=extend(D,U,P,rng,it%3)
        if len(P)>len(best):
            best=P;Q=[(i%n,i//n) for i in best];verify_two(Q)
            if len(best)>=goal:break
        it+=1
    return [(i%n,i//n) for i in best],it,time.monotonic()-start
if __name__=='__main__':
    n=19;s=open('../scratch-cache/adversarial-chain-n19-k6.log').read();r=re.search(r'RANK-TEST SURVIVOR actual traces (\d+) (\d+) (\[[0-9, ]+\])',s);n,k=map(int,r.groups()[:2]);m=0
    for z in ast.literal_eval(r.group(3)):m|=z
    st=time.monotonic();D=prep(n);print('precompute',time.monotonic()-st,flush=True)
    P,it,dt=find(D,((1<<(n*n))-1)^m,n,2*(n-k-2)+1,10);print(len(P),it,dt,P,flush=True)
