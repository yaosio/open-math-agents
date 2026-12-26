from collections import Counter
import json,time
def check(r,cap=100000):
    B,F,C=r['B'],r['F'],r['C'];missing=r['missing']
    masks=[sum(1<<(x^b)for b in B)for x in C]
    by=[sum(1<<i for i,m in enumerate(masks)if m>>j&1)for j in range(512)]
    con=[sum(1<<j for j,n in enumerate(masks)if m&n)for m in masks]
    DB={x^y for x in B for y in B if x!=y};need=set(range(1,512))-DB
    # every required missing internal diff must be formed from T candidates,
    # even before selecting exact-cover subset.
    CT=set(C)|set(F)
    if any(not any((x^d) in CT for x in CT)for d in need):return False,0,[]
    nodes=0;path=[]
    def dfs(M,R):
        nonlocal nodes
        nodes+=1
        if nodes>cap:return None
        if not M:
            T=F+[C[i]for i in path]
            return len({x^y for x in T for y in T if x!=y}|DB)==511
        m=M;best=None;k=1000
        while m:
            p=m&-m;m^=p;v=R&by[p.bit_length()-1];n=v.bit_count()
            if n<k:
                best=v;k=n
                if n<=1:break
        if not k:return False
        while best:
            p=best&-best;best^=p;i=p.bit_length()-1
            path.append(i);s=dfs(M^masks[i],R&~con[i])
            if s is not False:return s
            path.pop()
        return False
    s=dfs(missing,(1<<len(C))-1)
    return s,nodes,[C[i]for i in path] if s else []
if __name__=='__main__':
    rs=json.load(open('radius2/agent-signed-fourplanes-marked-r9.json'))
    h=Counter(); tot=0; start=time.time();un=[]
    for i,r in enumerate(rs):
        s,n,p=check(r,1000000);h[str(s)]+=1;tot+=n
        print(i,s,n,'tot',tot,'secs',round(time.time()-start,2),flush=True)
        if s:print('FOUND',r['B'],r['F']+p,flush=True);break
        if s is None:un.append(i)
    print(h,tot,'unresolved',un,flush=True)
