"""DIMACS certificate for the necessary reference-color pair constraints.
All arithmetic integer; reproduces the exact problem from trace masks.
Use any DRAT-capable SAT solver and independent DRAT checker. UNSAT
excludes that particular minority family, not whole board size.
"""
import re,sys,ast,itertools,json
def comparable(a,b):return (a[0]-b[0])*(a[1]-b[1])>0
def feasible(T):
    if any(comparable(a,b) for a,b in itertools.combinations(T,2)):return False
    if len(set(T))<=2:return True
    a,b,c=T
    D=max(abs(x-u)+abs(y-v) for (x,y),(u,v) in itertools.combinations(T,2))
    return abs((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))<D
def longest(U,n):
    D=[[0]*(n+1) for _ in range(n+1)]
    for y in range(1,n+1):
        for x in range(1,n+1):D[y][x]=max(D[y-1][x],D[y][x-1],D[y-1][x-1]+((x-1,y-1) in U))
    y=x=n;C=[]
    while x and y:
        if (x-1,y-1) in U and D[y][x]==D[y-1][x-1]+1:C.append((x-1,y-1));x-=1;y-=1
        elif D[y][x]==D[y-1][x]:y-=1
        else:x-=1
    return list(reversed(C))
def make(U,n,p,A=None):
    A=longest(U,n) if A is None else A;assert len(A)<=p
    V=sorted(set(U)|set(A));I={v:i for i,v in enumerate(V)};C=[]
    def lit(i,j):return i*p+j+1
    for i,v in enumerate(V):
        D=[j for j in range(p) if j>=len(A) or not comparable(v,A[j])]
        C.append([lit(i,j) for j in D])
        for j,k in itertools.combinations(D,2):C.append([-lit(i,j),-lit(i,k)])
        for j in range(p):
            if j not in D:C.append([-lit(i,j)])
    for j,v in enumerate(A):C.append([lit(I[v],j)])
    for i,j in itertools.combinations(range(len(V)),2):
        a,b=V[i],V[j]
        for k in range(p):
            bad=comparable(a,b) or (k<len(A) and not feasible((a,b,A[k])))
            if bad:C.append([-lit(i,k),-lit(j,k)])
    return len(V)*p,C,V,A
if __name__=='__main__':
    f=sys.argv[1]
    if f.endswith('.json'):
        d=json.load(open(f));n=d['n'];p=d['p'];A=list(map(tuple,d['anchors']));U=set(map(tuple,d['core']))|set(A)
    else:
        m=re.search(r'RANK-TEST SURVIVOR actual traces (\d+) (\d+) (\[[0-9, ]+\])',open(f).read())
        n,k=map(int,m.groups()[:2]);p=n-2-k;M=0
        for a in ast.literal_eval(m.group(3)):M|=a
        U={(x,y) for y in range(n) for x in range(n) if not M>>(y*n+x)&1};A=None
    v,C,V,A=make(U,n,p,A)
    with open(sys.argv[2],'w') as f:
        f.write(f'p cnf {v} {len(C)}\n')
        for c in C:f.write(' '.join(map(str,c))+' 0\n')
    print('n',n,'p',p,'points',len(V),'anchors',len(A),'variables',v,'clauses',len(C))
