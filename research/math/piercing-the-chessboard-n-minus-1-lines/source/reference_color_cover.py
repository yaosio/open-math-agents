"""Exact reference-chain anchored opposite-slope cover test for fixed U.
Any maximum increasing chain anchors distinct colors; leftover unanchored
colors are allowed. Anchored pair constraints represented by intervals;
nonanchor forbidden triples are lazily added. Solver UNSAT is diagnostic
until independently certified. A SAT result is checked by the exact
integer strip oracle and gives a genuine family of opposite lines.
"""
import argparse,itertools,ast,re,time
import z3 as Z
from integer_transversal import solve,verify

def comparable(a,b):return (a[0]-b[0])*(a[1]-b[1])>0
def badtri(T):
    if len(set(T))<3:return False
    a,b,c=T
    D=max(abs(x-u)+abs(y-v) for (x,y),(u,v) in itertools.combinations(T,2))
    det=abs((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))
    return det>=D
def admissible(T):
    return not any(comparable(a,b) for a,b in itertools.combinations(T,2)) and not (len(set(T))==3 and badtri(T))
def longest_chain(U,n):
    D=[[0]*(n+1) for _ in range(n+1)]
    for y in range(1,n+1):
        for x in range(1,n+1):D[y][x]=max(D[y-1][x],D[y][x-1],D[y-1][x-1]+((x-1,y-1) in U))
    y=x=n;C=[]
    while x and y:
        if (x-1,y-1) in U and D[y][x]==D[y-1][x-1]+1:
            C.append((x-1,y-1));x-=1;y-=1
        elif D[y][x]==D[y-1][x]:y-=1
        else:x-=1
    return list(reversed(C))
def interval(J):
    if not J:return None
    assert J==list(range(J[0],J[-1]+1)),J
    return J[0],J[-1]
def test(U,n,p,seconds):
    start=time.monotonic();A=longest_chain(U,n);q=len(A)
    if q>p:return 'CHAIN'
    V=sorted(U);I={v:i for i,v in enumerate(V)};C=[Z.Int(f'c{i}') for i in range(len(V))]
    s=Z.Solver()
    for i,v in enumerate(V):
        a=interval([j for j,w in enumerate(A) if not comparable(v,w)])
        choices=[]
        if a:choices.append(Z.And(C[i]>=a[0],C[i]<=a[1]))
        if q<p:choices.append(Z.And(C[i]>=q,C[i]<p))
        s.add(Z.Or(*choices))
    for j,v in enumerate(A):s.add(C[I[v]]==j)
    count=0
    for i,j in itertools.combinations(range(len(V)),2):
        a,b=V[i],V[j]
        if comparable(a,b):s.add(C[i]!=C[j]);count+=1;continue
        z=interval([k for k,w in enumerate(A) if admissible((a,b,w))])
        choices=[]
        if z:choices.append(Z.And(C[i]>=z[0],C[i]<=z[1]))
        if q<p:choices.append(C[i]>=q)
        s.add(Z.Implies(C[i]==C[j],Z.Or(*choices)));count+=1
    print('points',len(V),'anchors',q,'unanchored',p-q,'pair constraints',count,'build seconds',round(time.monotonic()-start,3),flush=True)
    it=learn=0
    while True:
        rem=seconds-(time.monotonic()-start)
        if rem<=0:return 'TIMEOUT'
        s.set(timeout=max(1,int(rem*1000)))
        r=s.check()
        if r!=Z.sat:
            print('RESULT',r,'models',it,'learned',learn,'seconds',round(time.monotonic()-start,3),flush=True)
            if r==Z.unknown:print(s.reason_unknown())
            return str(r)
        it+=1;m=s.model();G=[[] for _ in range(p)]
        for i,v in enumerate(V):G[m.eval(C[i]).as_long()].append(v)
        normals=[];bad=0
        for g in G:
            ans=solve(g)
            if verify(g,ans):
                assert not any(comparable(a,b) for a,b in itertools.combinations(g,2))
                normals.append(ans[1]);continue
            typ,T=ans
            assert typ=='triple' # rectangle entails a rising pair; constraints forbid it.
            a,b,c=[C[I[x]] for x in T]
            s.add(Z.Not(Z.And(a==b,b==c)));learn+=1;bad+=1
        if not bad:
            print('SAT verified normals',normals,'models',it,'learned',learn,'seconds',round(time.monotonic()-start,3),flush=True)
            return 'SAT'
        if it%100==0:print('models',it,'learned',learn,flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('file');ap.add_argument('--seconds',type=int,default=120);args=ap.parse_args()
    text=open(args.file).read()
    m=re.search(r'RANK-TEST SURVIVOR actual traces (\d+) (\d+) (\[[0-9, ]+\])',text)
    n,k=map(int,m.groups()[:2]);M=0
    for a in ast.literal_eval(m.group(3)):M|=a
    U={(x,y) for y in range(n) for x in range(n) if not M>>(y*n+x)&1}
    print('n',n,'k',k,'p',n-2-k)
    test(U,n,n-2-k,args.seconds)
