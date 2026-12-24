"""Falsification test of permanent-clear rule under reversible moves.
Exact finite search only on prior counterexamples; no universality claim."""
from importlib.machinery import SourceFileLoader
_w=SourceFileLoader("rw",str(__import__("pathlib").Path(__file__).with_name("revisit-reversible-witness.py"))).load_module()
from rw import *
def neighbors_all(Z,rows):
    R=dict(rows);A=dict(fac(Z))
    for p in set(A)|set(R):
        e=R.get(p,0);L=e+1;G0=G(p,L)
        g=next(int(d) for d in divisors(L) if Z*G(p,int(d))%G0==0)
        for K in range(g,L+A.get(p,0)+1,g):
            if K==L:continue
            d=K-L;num=Z*G(p,K)*p**max(0,-d);den=G0*p**max(0,d)
            assert num%den==0
            W=num//den;Q=R.copy()
            if K>1:Q[p]=K-1
            else:Q.pop(p,None)
            yield (W,tuple(sorted(Q.items()))),(p,d)

def test(n,sec=30):
    start=(n,());P=tuple(p for p,_ in fac(n));seen={start:None};queue=deque([start]);t=time.monotonic()
    while queue:
        if time.monotonic()-t>sec:return dict(n=n,status='timeout',states=len(seen))
        x=queue.popleft()
        Z,R=x
        if gcd(Z,n)==1:
            path=[]
            while seen[x]!=None:
                old,move=seen[x];path.append((move,x[0]));x=old
            return dict(n=n,status='witness',states=len(seen),path=path[::-1])
        for y,mv in neighbors_all(Z,R):
            if y in seen:continue
            U,_=y
            if any(Z%p!=0 and U%p==0 for p in P):continue
            seen[y]=(x,mv);queue.append(y)
    return dict(n=n,status='no permanent-clear reversible witness',states=len(seen))
if __name__=='__main__':
    for n in [90,210,2310]:
        print(json.dumps(test(n)),flush=True)
