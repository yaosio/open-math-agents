from itertools import combinations,product
from collections import Counter
def canon(P):return min(tuple(sorted(x^a for x in P))for a in P)
def partial(D):
    dd={x^y for x,y in combinations(D,2)}
    good=[sum(1<<y for y in range(64)if y!=x and x^y not in dd)for x in range(64)]
    out=set()
    def dfs(T,C):
        if len(T)==7:out.add(canon(T));return
        while C:
            if C.bit_count()<7-len(T):return
            b=C&-C;C^=b;x=b.bit_length()-1;dfs(T+[x],C&good[x])
    dfs([0],good[0]);return out
for w,n,ss in [(2,6,26),(3,6,26),(4,0,None),(5,0,None),(6,30,29)]:
    D=[0,1,2,4,8,16,32,(1<<w)-1]
    A=partial(D);h=Counter()
    for a in A:
        Y=set(range(64))-{d^x for d in D for x in a}
        assert len(Y)==8
        h[len({d^y for d in D for y in Y})]+=1
    assert len(A)==n and h==({ss:n}if n else {})
    print(w,len(A),h)
P=[]
for n in product(range(32),repeat=3):
    if sum(n)>31:continue
    n=n+(31-sum(n),)
    if all(16*n[i]+n[i^1]+n[i^2]>=128 for i in range(4)):P.append(n)
def cp(n):return min(tuple(n[i^t^0]for i in [0,1,2,3])for t in range(4))
# Swapping the two singleton axes 1,2 is also allowed
p={min(cp(n),cp((n[0],n[2],n[1],n[3])))for n in P}
assert p=={(7,8,8,8),(7,8,9,7)}
print('occupancies',sorted(p))
