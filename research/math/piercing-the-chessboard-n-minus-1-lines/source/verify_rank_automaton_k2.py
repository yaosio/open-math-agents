"""Independent exact closure-certificate replay for all-n k=2 exclusion.
Checks complete rational automata independently (affine interval crossing
samples), then checks every initial state and closure under every legal
successor, rejecting only explicit determinant/mixed-slope obstructions.
Does not import the search, integer-transversal solver or Z3.
"""
import gzip,json,sys,time
from fractions import Fraction as F
from itertools import combinations,product
from functools import lru_cache
from collections import Counter
W=5;S=list(product(range(W),repeat=2));AL=(1<<25)-1;SM=sum(1<<i for i,(x,y) in enumerate(S) if x<4 and y<4)
def bits(m):return [i for i in range(25) if m>>i&1]
def mask_of(A):return sum(1<<i for i in set(A))
@lru_cache(None)
def up(m):return mask_of(i for i,(x,y) in enumerate(S) if any(S[j][0]<=x and S[j][1]<=y for j in bits(m)))
@lru_cache(None)
def down(m):return mask_of(i for i,(x,y) in enumerate(S) if any(x<=S[j][0] and y<=S[j][1] for j in bits(m)))
def val(e,s):return e[0]+e[1]*s
def independently_feasible(L,H,lowers,uppers):
    # A finite set of affine strict inequalities changes truth only at
    # its zeroes. Test every open subinterval, not just one chamber midpoint.
    ds=[(u[0]-l[0],u[1]-l[1]) for l in lowers for u in uppers if l is not None and u is not None]
    cuts=sorted({L,H}|{ -a/b for a,b in ds if b and L<-a/b<H})
    return any(all(a+b*(s+t)/2>0 for a,b in ds) for s,t in zip(cuts,cuts[1:]))
def actual_profiles():
    ev={(F(y)+F(side,2),F(-x)+F(side,2)) for x,y in S for side in (-1,1)}
    cuts={F(0),F(1)}
    for e,g in combinations(ev,2):
        if e[1]!=g[1]:
            c=(g[0]-e[0])/(e[1]-g[1])
            if 0<c<1:cuts.add(c)
    cuts=sorted(cuts);P=[]
    for L,H in zip(cuts,cuts[1:]):
        s=(L+H)/2
        es=sorted(ev,key=lambda e:val(e,s),reverse=True)
        bounds=[None]+es+[None]
        windows=list(zip(bounds[1:],bounds[:-1]))
        Ms=[];adj=[]
        for lo,hi in windows:
            b=(val(lo,s)+val(hi,s))/2 if lo and hi else val(lo,s)+1 if lo else val(hi,s)-1
            Ms.append(mask_of(j for j,(x,y) in enumerate(S) if abs(y-s*x-b)<(1+s)/2))
        def shift(e):return (e[0]+1,e[1]-1) if e is not None else None
        for i,(lo,hi) in enumerate(windows):
            A=[]
            for j in range(i,len(windows)):
                lo2,hi2=windows[j]
                if independently_feasible(L,H,[lo,shift(lo2)],[hi,shift(hi2)]):A.append(j)
            adj.append(A)
        P.append({'slope_range':[str(L),str(H)],'swap':False,'masks':Ms,'next':adj})
        P.append({'slope_range':[str(L),str(H)],'swap':True,'masks':[mask_of(5*y+x for x,y in (S[j] for j in bits(m))) for m in Ms],'next':adj})
    return P

@lru_cache(None)
def bad_component(C,P,R):
    V=set(bits(C));graph={x:set() for x in V}
    for a,b in combinations(V,2):
        x,y=S[a];u,v=S[b]
        mi=5*min(x,u)+min(y,v);ma=5*max(x,u)+max(y,v)
        if (P>>mi&1) and (R>>ma&1):graph[a].add(b);graph[b].add(a)
    while V:
        a=V.pop();Q=[a]
        for i in Q:
            for j in graph[i]&V:V.remove(j);Q.append(j)
        pts=[S[i] for i in Q]
        # Both strict signs in one class already an impossibility.
        signs={(x-u)*(y-v)>0 for (x,y),(u,v) in combinations(pts,2) if x!=u and y!=v}
        if len(signs)>1:return True
        for a,b,c in combinations(pts,3):
            d=abs((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))
            D=max(abs(x-u)+abs(y-v) for (x,y),(u,v) in combinations((a,b,c),2))
            if D>0 and d>=D:return True
    return False

def replay_pair(A,B,vis):
    na,nb=len(A['masks']),len(B['masks']);N=na*nb
    allowed=[AL^(A['masks'][i]|B['masks'][j]) for i in range(na) for j in range(nb)]
    adj=[tuple(a*nb+b for a in A['next'][i] for b in B['next'][j]) for i in range(na) for j in range(nb)]
    # Backward closures are the least finite fixed point of these equations.
    # With ordered transitions, compute strict successors first then iterate
    # the self-loop to closure, independently of the search's one-step rule.
    D=[set() for _ in allowed]
    for i in range(N-1,-1,-1):
        D[i].add(AL)
        for j in adj[i]:
            assert j>=i
            if j>i:D[i].update(down(allowed[j]&r) for r in D[j])
        if i in adj[i]:
            while True:
                more={down(allowed[i]&r) for r in D[i]}-D[i]
                if not more:break
                D[i].update(more)
    seen={tuple(t) for t in vis};assert len(vis)==len(seen)
    for i in range(N):assert (i,AL,SM,-1,0) in seen
    opts=Counter()
    for i,P,Q,Rprev,h in seen:
        assert 0<=i<N and up(P)==P and up(Q)&SM==Q
        assert Rprev==-1 or down(Rprev)==Rprev
        assert 0<=h<=3
        U=allowed[i];pn=up(P&U);qn=up(Q&U&SM)&SM;hn=min(h+1,3)
        for R in D[i]:
            if Rprev!=-1 and down(U&R)!=Rprev:continue
            opts['tested']+=1
            if bad_component(P&R&U,P,R):
                opts['blocked']+=1;continue
            # At a real final rank, empty p+1-chain reachability is forbidden.
            if hn==3 and R==AL:
                for j in adj[i]:assert allowed[j]&qn&SM,('survivor',i,P,Q,R,j)
            # Valid transitions are contained in the finite invariant.
            for j in adj[i]:
                if any(down(allowed[j]&r)==R for r in D[j]):
                    assert (j,pn,qn,R,hn) in seen,('missing successor',i,j,pn,qn,R,hn)
    return len(seen),opts

def main():
    st=time.monotonic()
    with gzip.open(sys.argv[1],'rt') as f:
        header=json.loads(next(f));P=actual_profiles()
        assert header['profiles']==P
        expected={(i,j) for i in range(0,len(P),2) for j in range(len(P)) if j%2 or j>=i}
        count=Counter();n=0
        for line in f:
            row=json.loads(line);i,j=row['pair']
            assert (i,j) in expected and row['status']=='EXHAUSTED'
            expected.remove((i,j));v,c=replay_pair(P[i],P[j],row['visited'])
            n+=v;count.update(c)
        assert not expected
    print('PASS profiles',len(P),'states',sum(len(p['masks']) for p in P),
          'edges',sum(sum(map(len,p['next'])) for p in P),
          'profile pairs',126,'closure states',n,'option checks',dict(count),
          'seconds',round(time.monotonic()-st,3),flush=True)
if __name__=='__main__':main()
