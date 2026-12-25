"""Independent brute-force small random audit of the abstract direct search."""
import random,itertools
rng=random.Random(981733)
def solve(F,B,X,E,K):
    bad=lambda a,b: (min(a,b),max(a,b)) in E
    C={x:frozenset(f for f in F if bad(x,f)) for x in X}
    Q={x:tuple(frozenset(v for v in A+D if bad(x,v)) for A,D in B) for x in X}
    T={x:frozenset(j for j,v in enumerate(Q[x]) if v) for x in X}
    def loss(j,D):
        A,Z=B[j]
        a=[v for v in A if v not in D];z=[v for v in Z if v not in D]
        return len(A)-max(len(S)+sum(not any(bad(v,w) for w in S) for v in z)
            for r in range(len(a)+1) for S in itertools.combinations(a,r))
    def data(Y):
        U=frozenset().union(*(C[x] for x in Y))
        D=tuple(frozenset().union(*(Q[x][j] for x in Y)) for j in range(len(B)))
        return U,D,len(U)+sum(loss(j,d) for j,d in enumerate(D))
    def rec(Y,R):
        U,D,cost=data(Y)
        if len(Y)>cost:return True
        if len(Y)>=K or cost>=K:return False
        R=[x for x in R if data(Y+[x])[2]<K]
        if len(Y)+len(R)<=cost:return False
        choices=[]
        for f in U:
            if sum(f in C[x] for x in Y)==1:choices.append([x for x in R if f in C[x]])
        for j,d in enumerate(D):
            for x in Y:
                e=frozenset().union(*(Q[w][j] for w in Y if w!=x))
                if loss(j,e)<loss(j,d):choices.append([w for w in R if Q[w][j]-e])
        touches=frozenset().union(*(T[x] for x in Y))
        hit=min(choices,key=len) if choices else [x for x in R if C[x]&U or T[x]&touches]
        for x in hit:
            R.remove(x)
            if rec(Y+[x],[v for v in R if not bad(x,v)]):return True
        return False
    brute=any(data(Y)[2]<len(Y) for k in range(1,K+1) for Y in itertools.combinations(X,k)
              if not any(bad(a,b) for a,b in itertools.combinations(Y,2)))
    direct=any(rec([x],[v for v in X[i+1:] if not bad(x,v)]) for i,x in enumerate(X))
    assert brute==direct,(F,B,X,E,K,brute,direct)
    return brute
yes=no=0
for trial in range(1000):
    F=list(range(rng.randrange(1,5)));n=len(F);B=[];E=set()
    for _ in range(rng.randrange(1,4)):
        r=rng.randrange(1,4);A=list(range(n,n+r));Z=list(range(n+r,n+2*r));n+=2*r;B.append((A,Z))
        E|={(a,z) for a,z in zip(A,Z)}
        E|={(a,z) for a in A for z in Z if rng.random()<.4}
    X=list(range(n,n+rng.randrange(2,10)))
    prob=rng.uniform(.1,.65)
    E|={(a,x) for x in X for a in range(x) if rng.random()<prob}
    if solve(F,B,X,E,rng.randrange(1,min(len(X),6)+1)):yes+=1
    else:no+=1
print("EXACT agreement:",yes,"positive",no,"negative abstract graph cases")
