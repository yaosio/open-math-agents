from collections import Counter
import time
def readcases(fname):
    l=iter(open(fname))
    for h in l:
        n,f,c=map(int,h.split())
        B,F,C=[list(map(int,next(l).split()))for _ in range(3)]
        assert (len(B),len(F),len(C))==(n,f,c)
        yield B,F,C
def dif(T):return sum(1<<i for i in {x^y for x in T for y in T if x!=y})
def cover(B,F,C,N,visit,cap):
    F=list(F);C=list(C)
    M=((1<<N)-1)^sum(1<<x for x in {b^f for b in B for f in F})
    masks=[sum(1<<(x^b)for b in B)for x in C]
    by=[sum(1<<i for i,m in enumerate(masks)if m>>j&1)for j in range(N)]
    con=[sum(1<<j for j,n in enumerate(masks)if m&n)for m in masks]
    nodes=0;sols=0;path=[]
    def dfs(M,R):
        nonlocal nodes,sols
        nodes+=1
        if nodes>cap:return None
        if not M:
            sols+=1;return visit(F+[C[i]for i in path])
        m=M;best=None;k=1000
        while m:
            p=m&-m;m^=p;v=R&by[p.bit_length()-1];n=v.bit_count()
            if n<k:best=v;k=n
            if n<=1:break
        if not k:return False
        while best:
            p=best&-best;best^=p;i=p.bit_length()-1
            path.append(i);s=dfs(M^masks[i],R&~con[i])
            if s is not False:return s
            path.pop()
        return False
    s=dfs(M,(1<<len(C))-1)
    return s,nodes,sols
def case(B,F,C,N=256,cap=1000000):
    DB=dif(B);allD=(1<<N)-2
    rootS=[]
    def rr(T):rootS.append(T);return False
    s,n,r=cover(B,F,C,N,rr,cap)
    if s is None:return None,n,r,0,0
    if not rootS:return False,n,r,0,0
    # T1 ordinary exact complement normalized to contain zero.
    C1=[x for x in range(1,N)if not(DB>>x&1)]
    # T0 requires no overlap-coverage constraints beyond the signed tiling,
    # but to cover nonzero U dirs, T0+T1 internal differences union must cover all.
    needs=[(allD&~(DB|dif(T)),T)for T in rootS]
    needs=[(d,T)for d,T in needs if d.bit_count()<=120]
    if not needs:return False,n,r,0,0
    def tt(T):
        D=dif(T)
        for d,t in needs:
            if not(d&~D) and len({x^y for x in t for y in T})==N:
                print('SOL',B,t,T,flush=True);return True
        return False
    s2,n2,r2=cover(B,[0],C1,N,tt,cap)
    return s2,n,r,n2,r2
if __name__=='__main__':
    start=time.time();h=Counter();total=[0,0,0,0]
    for i,(B,F,C) in enumerate(readcases('radius2/agent-signed-fourplanes-r8.txt')):
        s,*n=case(B,F,C);h[str(s)]+=1
        for j,x in enumerate(n):total[j]+=x
        print(i,s,n,'total',total,'secs',round(time.time()-start,2),flush=True)
        if s:break
    print(h,flush=True)
