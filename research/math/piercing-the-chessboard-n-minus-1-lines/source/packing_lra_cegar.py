"""Continuous exact ascending strip selection, replacing discrete trace
catalogs by 2*k rational unknowns and open strip predicates. Obstruction
cuts are exact; exploratory solver status is not an independent proof.
"""
import time,sys,itertools,json
import z3 as Z
from capacity2_greedy import find
from residual_packing import verify_two
from packing_cegar import dihedral
from cover_cegar import desc_cover
from monotone_chain_obstruction import chainlen
from pathlib import Path
def run(n,k,seconds,table,out):
    start=time.monotonic();p=n-k-2;N=n*n;B=(N+7)//8
    a=Path(table).read_bytes();D=[[int.from_bytes(a[(i*N+j)*B:(i*N+j+1)*B],'little') for j in range(N)] for i in range(N)]
    A=[Z.Real(f'a{i}') for i in range(k)];C=[Z.Real(f'c{i}') for i in range(k)]
    S=Z.Solver()
    H={(x,y):Z.Bool(f'h{x}_{y}') for x,y in itertools.product(range(n),repeat=2)}
    for i in range(k):
        S.add(A[i]>=0,A[i]<=1,C[i]>=-n,C[i]<=n)
        if i:S.add(Z.Or(A[i]>A[i-1],Z.And(A[i]==A[i-1],C[i]>=C[i-1])))
    for (x,y),h in H.items():
        z=[A[i]*(x+y)-x-C[i] for i in range(k)]
        S.add(h==Z.Or(*[Z.And(v> -Z.RealVal('1/2'),v<Z.RealVal('1/2')) for v in z]))
    def cut(P,bound):
        for Q in dihedral(P,n):S.add(Z.PbGe([(H[v],1) for v in Q],bound))
    for d in range(1-n,n):
        Q=[v for v in H if v[0]-v[1]==d]
        if len(Q)>p:S.add(Z.PbGe([(H[v],1) for v in Q],len(Q)-p))
    W=n-p;prev=None
    for r in range(p+1):
        R=[[Z.Bool(f'r{r}_{a}_{b}') for b in range(W)] for a in range(W)]
        U=[[Z.Bool(f'u{r}_{a}_{b}') for b in range(W)] for a in range(W)]
        for a in range(W):
            for b in range(W):
                hit=H[(r+a,r+b)]
                if prev is None:S.add(Z.Or(hit,R[a][b]))
                else:S.add(Z.Or(hit,Z.Not(prev[a][b]),R[a][b]))
                S.add(Z.Implies(R[a][b],U[a][b]))
                if a:S.add(Z.Implies(U[a-1][b],U[a][b]))
                if b:S.add(Z.Implies(U[a][b-1],U[a][b]))
        prev=U
    for a in range(W):
        for b in range(W):S.add(Z.Not(prev[a][b]))
    # Verified seed cuts, same as discrete pilot.
    learn=[]
    if (n,k)==(19,6):
        P=[(0,5),(1,3),(1,7),(2,8),(2,11),(3,12),(4,13),(5,14),(6,15),(7,16),(8,17),(9,18),(10,0),(11,1),(12,2),(13,3),(14,4),(15,5),(16,6),(16,9),(17,10),(17,12),(18,13),(18,15)]
        verify_two(P);cut(P,2)
        for P in json.load(open('../scratch-cache/cover-cegar-n19-k6.json'))['cuts']:cut(P,1)
    print('stage1 assertions',len(S.assertions()),'real variables',2*k,'seconds',time.monotonic()-start,flush=True)
    def save():Path(out).write_text(json.dumps({'n':n,'k':k,'cuts':learn,'status':'exploratory'},indent=1))
    counts={'packing':0,'pair':0,'unknown':0}
    for it in range(100000):
        rem=seconds-(time.monotonic()-start)
        if rem<=0:break
        S.set(timeout=max(1,int(1000*rem)))
        r=S.check()
        if r!=Z.sat:print('stage1',r,it,S.reason_unknown() if r==Z.unknown else '',time.monotonic()-start,flush=True);break
        M=S.model();U={v for v,h in H.items() if not Z.is_true(M.eval(h,model_completion=True))}
        mask=sum(1<<(n*y+x) for x,y in U)
        assert chainlen(mask,n)<=p
        P,_,dt=find(D,mask,n,2*p+1,.15)
        if len(P)>2*p:
            verify_two(P);bound=len(P)-2*p;typ='packing'
        else:
            typ,P,_=desc_cover(U,n,p)
            if typ!='cut':print('stage2',typ,it,flush=True);counts['unknown']+=1;break
            typ='pair';bound=1
        cut(P,bound);counts[typ]+=1
        learn.append({'kind':typ,'points':P,'threshold':bound})
        if it%5==0:print('iteration',it,'counts',counts,'core',len(P),'seconds',round(time.monotonic()-start,3),flush=True);save()
    save();print('DONE',counts,time.monotonic()-start,flush=True)
if __name__=='__main__':
    run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],sys.argv[5])
