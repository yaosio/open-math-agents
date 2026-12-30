"""Fast capacity-two separator for fixed-board CEGAR. Proof is the
verified packing itself; SAT model/unsat status is exploratory unless
separately certified. No results for arbitrary board size inferred.
"""
import json,itertools,time,sys,random,argparse
from pathlib import Path
from pysat.card import CardEnc,EncType
from cover_cegar import prep,desc_cover
from capacity2_greedy import find
from residual_packing import verify_two
def dihedral(P,n):
    for sw,rev in itertools.product(range(2),repeat=2):
        yield [(n-1-x if rev else x,n-1-y if rev else y) for x,y in ((b,a) if sw else (a,b) for a,b in P)]
def run(n,k,seconds,table,out):
    start=time.monotonic();p=n-k-2;N=n*n;B=(N+7)//8
    a=Path(table).read_bytes();assert len(a)==N*N*B
    D=[[int.from_bytes(a[(i*N+j)*B:(i*N+j+1)*B],'little') for j in range(N)] for i in range(N)]
    G,_,S,nv=prep(n,k,False,True);t=len(G);full=(1<<N)-1;learn=[]
    def cv(x,y):return t+n*y+x+1
    def cut(P,threshold):
        nonlocal nv
        if threshold==1:S.add_clause([cv(x,y) for x,y in P]);return
        C=CardEnc.atleast([cv(x,y) for x,y in P],threshold,top_id=nv,encoding=EncType.seqcounter)
        nv=max(nv,C.nv)
        for z in C.clauses:S.add_clause(z)
    def learn_pack(P):
        h=len(P)-2*p;assert h>0;verify_two(P)
        for Q in dihedral(P,n):cut(Q,h)
        learn.append({'kind':'packing','points':P,'threshold':h})
    def persist():
        Path(out).write_text(json.dumps({'n':n,'k':k,'cuts':learn,'status':'exploratory'},indent=1))
    # Seed certified pair cores and known capacity2 packing.
    if (n,k)==(19,6):
        P=[(0,5),(1,3),(1,7),(2,8),(2,11),(3,12),(4,13),(5,14),(6,15),(7,16),(8,17),(9,18),(10,0),(11,1),(12,2),(13,3),(14,4),(15,5),(16,6),(16,9),(17,10),(17,12),(18,13),(18,15)]
        learn_pack(P)
        for P in json.load(open('../scratch-cache/cover-cegar-n19-k6.json'))['cuts']:
            for Q in dihedral(P,n):cut(Q,1)
    # Minimality not needed; choose all existing k maximal traces.
    S.set_phases([i+1 for i in sorted(range(t),key=lambda i:G[i].bit_count(),reverse=True)[:k]])
    counts={'packing':0,'pair':0,'unknown':0}
    for it in range(100000):
        if time.monotonic()-start>=seconds:break
        S.conf_budget(60000);r=S.solve_limited()
        if r is not True:print('stage1',r,it,'seconds',time.monotonic()-start,flush=True);break
        M=set(S.get_model());sel=[i for i in range(1,t+1) if i in M];assert len(sel)==k
        U=full
        for i in sel:U&=~G[i-1]
        P,_,dt=find(D,U,n,2*p+1,.15)
        if len(P)>2*p:learn_pack(P);counts['packing']+=1
        else:
            Q={(x,y) for y in range(n) for x in range(n) if U>>(n*y+x)&1}
            typ,P,yt=desc_cover(Q,n,p)
            if typ!='cut':
                print('stage2',typ,it,flush=True);counts['unknown']+=1;break
            for Q in dihedral(P,n):cut(Q,1)
            learn.append({'kind':'pair','points':P,'threshold':1});counts['pair']+=1
        if it%5==0:print('iter',it,'counts',counts,'cells',len(P),'seconds',round(time.monotonic()-start,3),flush=True);persist()
    persist();print('done',counts,'seconds',time.monotonic()-start,flush=True)
if __name__=='__main__':
    n,k=int(sys.argv[1]),int(sys.argv[2]);run(n,k,int(sys.argv[3]),sys.argv[4],sys.argv[5])
