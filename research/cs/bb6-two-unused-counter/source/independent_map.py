"""Independent direct reset formula. Only flag-zero branch with a set even bit."""
def even_first(N):
    # Inspect successive base-four digits, no full-length alternating mask.
    e=0; x=N
    while x and not x&1:
        e+=2;x>>=2
    return e if x else None
def direct(n,k):
    N=n+1
    assert 0<N<=1<<k
    e=even_first(N)
    if e is None:return None
    s=5*e//2+2
    prev=-1;r=0
    for p in range(e+1):
        if N>>p&1:
            j=p-prev-1
            r+=((1<<(j+2))-1)<<(s-5*(prev+1)//2-2)
            prev=p
    assert prev==e
    Q=N>>(e+1)
    K=k+s+1
    Nnext=(1<<(K-1))+Q-r
    assert 0<Nnext<=1<<K
    return Nnext-1,K,e
if __name__=='__main__':
    from counted_overflow import counted_map,seed
    import time
    n,k,_,_=seed()
    maxe=0;lastmixed=0;maxgap=0;start=time.monotonic()
    for i in range(100000):
        z=direct(n,k);assert z is not None
        y=counted_map(n,k);assert y[0]=='a0' and z[:2]==y[1:3]
        n,k,e=z;maxe=max(maxe,e)
        if e%4==2:
            maxgap=max(maxgap,i-lastmixed);lastmixed=i
        if i%20000==19999: print(i+1,'right bit length',k,'max e',maxe,'largest observed mixed-marker insertion gap',maxgap,'seconds',round(time.monotonic()-start,3),flush=True)
    print('100000 exact independent formula matches; no theorem beyond checked domain',flush=True)
