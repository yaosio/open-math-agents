"""All-k necessary lower bound for opposite-slope cover:
a strict SW->NE chain of finite geometric patterns consumes sum of their
individual cover numbers. Local pattern weights are exact descending-trace
cover optima; no fractional or arbitrary finite-n extrapolation.
"""
import re,ast,sys,itertools,time
from functools import lru_cache
from affine_traces import traces
from monotone_chain_obstruction import ascending,chainlen
def local_cover(W):
    F=[]
    for m in traces(W)[0]:
        if ascending(m,W):
            rev=sum(1<<((W-1-y)*W+x) for y in range(W) for x in range(W) if m>>(y*W+x)&1)
            F.append(rev)
    maximal=[]
    for m in sorted(set(F),key=int.bit_count,reverse=True):
        if not any(m&~q==0 for q in maximal):maximal.append(m)
    owners=[[m for m in maximal if m>>i&1] for i in range(W*W)]
    @lru_cache(None)
    def dp(m):
        if not m:return 0
        # One mandatory point in smallest incidence class.
        i=min((i for i in range(W*W) if m>>i&1),key=lambda j:len(owners[j]))
        best=m.bit_count()
        for a in owners[i]:
            best=min(best,1+dp(m&~a))
            if best==1:break
        return best
    return dp,len(maximal)

def weighted(U,n,W):
    weight,T=local_cover(W)
    D=[[0]*(n+1) for _ in range(n+1)]
    path=[[None]*(n+1) for _ in range(n+1)]
    for y in range(1,n+1):
        for x in range(1,n+1):
            if D[y-1][x]>=D[y][x-1]:D[y][x]=D[y-1][x];path[y][x]=(y-1,x,None)
            else:D[y][x]=D[y][x-1];path[y][x]=(y,x-1,None)
            for h in range(1,min(W,y)+1):
                for w in range(1,min(W,x)+1):
                    P=[(a,b) for b in range(y-h,y) for a in range(x-w,x) if (a,b) in U]
                    m=sum(1<<((b-y+h)*W+a-x+w) for a,b in P)
                    z=weight(m)+D[y-h][x-w]
                    if z>D[y][x]:
                        D[y][x]=z;path[y][x]=(y-h,x-w,(tuple(P),weight(m)))
    y=x=n;cert=[]
    while x and y:
        y,x,P=path[y][x]
        if P:cert.append(P)
    return D[n][n],cert[::-1],T,weight.cache_info()

if __name__=='__main__':
    a=open(sys.argv[1]).read();m=re.search(r'RANK-TEST SURVIVOR actual traces (\d+) (\d+) (\[[0-9, ]+\])',a)
    n,k=map(int,m.groups()[:2]);p=n-k-2;F=ast.literal_eval(m.group(3));M=0
    for x in F:M|=x
    U={(x,y) for y in range(n) for x in range(n) if not M>>(y*n+x)&1}
    print('n,k,p',n,k,p,'U',len(U),'LIS',chainlen(sum(1<<(y*n+x) for x,y in U),n))
    for W in map(int,sys.argv[2:]):
        st=time.monotonic();z,cert,T,info=weighted(U,n,W);print('W',W,'bound',z,'target',p,'trace masks',T,'cache',info,'seconds',round(time.monotonic()-st,3),flush=True)
        print('certificate',cert,flush=True)
