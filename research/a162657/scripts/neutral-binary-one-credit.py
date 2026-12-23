"""For fixed target core and binary length, test maximal neutral odd
forest with zero or one charged endpoint. With exact factorization the
criterion is complete for the fixed core; here large stock factorization
can be partial, so only positive gcd witnesses are certified by probes."""
from pathlib import Path
ns={};exec(Path(__file__).with_name('canonical-pair-probe.py').read_text().split('pairs=')[0],ns)
v,row,roots,factorint,isprime,n_order,prod,gcd=(ns[s] for s in ('v','row','roots','factorint','isprime','n_order','prod','gcd'))

def probe(p,q,a,b,x,y,L,j,k):
    h=L-1;F=row(p,x+1)*row(q,y+1)*row(2,L)
    bp,bq=v(row(2,L),p),v(row(2,L),q)
    if bp>j or bq>k:return None
    need=(j-bp,k-bq)
    stock=v(F,2)
    R1,c1=roots(p,x+1);R2,c2=roots(q,y+1);R3,c3=roots(2,L)
    candidates=(R1|R2|R3)-{2,p,q}
    def closure(queue):
        seen=set();neutral=set();end=set();que=list(queue)
        for r in que:
            if r in seen or r in {2,p,q}:continue
            seen.add(r);c=(v(r+1,p),v(r+1,q))
            if c!=(0,0):
                if c==need:end.add(r)
                continue
            neutral.add(r)
            for s in factorint(r+1,limit=3000):
                s=int(s)
                if s<2**64 and isprime(s) and s not in seen and s not in {2,p,q}:que.append(s)
        return neutral,end
    N,E=closure(candidates)
    if need==(0,0):opts=[None]
    else:opts=sorted(E)
    for t in opts:
        H=N.copy()
        if t is not None:
            H.add(t)
            extra,_=closure([int(s) for s in factorint(t+1,limit=3000) if int(s)<2**64 and isprime(s)])
            H|=extra
        if stock+sum(v(r+1,2) for r in H)>=h:
            m=p**x*q**y*2**h*prod(H);sg=F*prod(r+1 for r in H)
            assert m//gcd(m,sg)==p**a*q**b
            return h,t,len(H),sorted(H),c1 and c2 and c3
    return None
if __name__=='__main__':
 p,q=101,107;a,b=51,9
 for L in [80,100,106,30,40,50,60,70,90,120,150]:
  for x,y,j,k in [(53,9,1,0),(52,10,1,0),(51,10,0,1)]:
   out=probe(p,q,a,b,x,y,L,j,k)
   if out:print('success',x,y,L,out,flush=True)
 print('done partial factorization probe')
