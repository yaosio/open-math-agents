"""Translate/transpose/reflect/independently stretch proven local descending
cover obstructions. A weighted strict SW->NE sequence of occurrences
gives a valid lower bound. No line can cover two separated patterns."""
import re,ast,sys,json
from itertools import product

def embeddings(Q,n):
    Q=list(Q);out=set()
    for tr,rev in product(range(2),repeat=2):
        R=[(y,x) if tr else (x,y) for x,y in Q]
        if rev:R=[(-x,-y) for x,y in R]
        a=min(x for x,y in R);b=min(y for x,y in R)
        R=[(x-a,y-b) for x,y in R]
        w=max(x for x,y in R);h=max(y for x,y in R)
        for sx in range(1,1+(n-1)//max(1,w)):
            for sy in range(1,1+(n-1)//max(1,h)):
                for dx in range(n-w*sx):
                    for dy in range(n-h*sy):
                        out.add(tuple(sorted((dx+sx*x,dy+sy*y) for x,y in R)))
    return out

def bound(U,n,patterns):
    ends={};num=0
    for Q,w in patterns:
        for K in embeddings(Q,n):
            if not set(K)<=U:continue
            x0=min(x for x,y in K);x1=max(x for x,y in K);y0=min(y for x,y in K);y1=max(y for x,y in K)
            ends.setdefault((x1+1,y1+1),[]).append((x0,y0,K,w));num+=1
    D=[[0]*(n+1) for _ in range(n+1)];why=[[None]*(n+1) for _ in range(n+1)]
    for y in range(1,n+1):
        for x in range(1,n+1):
            if D[y-1][x]>=D[y][x-1]:D[y][x]=D[y-1][x];why[y][x]=(y-1,x,None)
            else:D[y][x]=D[y][x-1];why[y][x]=(y,x-1,None)
            if (x-1,y-1) in U and D[y-1][x-1]+1>D[y][x]:
                D[y][x]=D[y-1][x-1]+1;why[y][x]=(y-1,x-1,(((x-1,y-1),),1))
            for a,b,K,w in ends.get((x,y),[]):
                if D[b][a]+w>D[y][x]:D[y][x]=D[b][a]+w;why[y][x]=(b,a,(K,w))
    y=x=n;cert=[]
    while x and y:
        y,x,v=why[y][x]
        if v:cert.append(v)
    return D[n][n],num,cert[::-1]

if __name__=='__main__':
    m=re.search(r'RANK-TEST SURVIVOR actual traces (\d+) (\d+) (\[[0-9, ]+\])',open(sys.argv[1]).read())
    n,k=map(int,m.groups()[:2]);M=0
    for a in ast.literal_eval(m.group(3)):M|=a
    U={(x,y) for y in range(n) for x in range(n) if not M>>(y*n+x)&1}
    patterns=[
        ([(0,0),(0,2),(2,0)],2), # determinant obstruction
        ([(0,2),(2,3),(3,4),(1,0),(4,0),(5,1),(6,2)],4), # seven-point core
    ]
    if len(sys.argv)>2:
        P=json.load(open(sys.argv[2]))['weighted']
        patterns += [(list(map(tuple,q['points'])),q['weight']) for q in P]
    z,num,cert=bound(U,n,patterns)
    print('n,k,p',n,k,n-k-2,'weighted bound',z,'matched patterns',num)
    print('certificate',cert)
