import json, itertools, math
def disc(w,k):
    c=[0]*k; lo=[[0]*k for _ in range(k)]; hi=[[0]*k for _ in range(k)]
    for x in w:
        c[x]+=1
        for i in range(k):
            for j in range(i):
                d=c[i]-c[j]; lo[i][j]=min(lo[i][j],d); hi[i][j]=max(hi[i][j],d)
    return max(hi[i][j]-lo[i][j] for i in range(k) for j in range(i))
def db(w,k,n):
    return len(w)==k**n and len({tuple(w[(i+j)%len(w)] for j in range(n)) for i in range(len(w))})==len(w)
u=json.load(open('alphabet-extension/old2.json'));v=json.load(open('ordered-token-graph/ordered-3-3.json'))
assert db(u,2,3) and db(v,3,3)
for ru,rv in itertools.product([False,True],repeat=2):
    a=u[::-1] if ru else u;b=v[::-1] if rv else v
    w=[3*a[t%len(a)]+b[t%len(b)] for t in range(len(a)*len(b))]
    assert db(w,6,3)
    print('reverse',ru,rv,'component discrepancy',disc(a,2),disc(b,3),'product',disc(w,6))
