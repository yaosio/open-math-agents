"""Bounded integer feasibility pilot on k6 remaining averaged boxes.
No unsupported negative claims: solver statuses aren't certificates.
Connected witnesses independently replay. Cyclic inversion halves boxes.
"""
from agent_difference_lp_audit import *
from agent_difference_lift import verify as verify_lift
import numpy as np,time
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix,vstack

def components(chosen):
    G=defaultdict(set)
    for s,t,l in chosen:G[s].add(t);G[t].add(s)
    C=[];seen=set()
    for s in G:
        if s in seen:continue
        S={s};Q=[s]
        for u in Q:
            for v in G[u]:
                if v not in S:S.add(v);Q.append(v)
        seen|=S;C.append(S)
    return C

def makeword(chosen,k):
    start=((0,)*k,0,0);G=defaultdict(list)
    for s,t,l in chosen:G[s].append(t)
    seq=[];Q=[start]
    while Q:
        s=Q[-1]
        if G[s]:Q.append(G[s].pop())
        else:seq.append(Q.pop())
    seq=seq[::-1];assert len(seq)==k*k+1
    W=[s[1]for s in seq[:-1]]
    assert W[:3]==[0,0,0] and Counter(W)=={i:k for i in range(k)}
    D=[(W[(i+1)%(k*k)]-W[i])%k for i in range(k*k)]
    assert len({(D[i],D[(i+1)%(k*k)])for i in range(k*k)})==k*k
    return W

def integer_metric(k,W,limit=2):
    C=[0]*k;lo=[[0]*k for _ in range(k)];hi=[[0]*k for _ in range(k)]
    for a in W:
        C[a]+=1
        for a in range(k):
            for b in range(k):
                lo[a][b]=min(lo[a][b],C[a]-C[b]);hi[a][b]=max(hi[a][b],C[a]-C[b])
    A=[];L=[];U=[]
    def row(terms,l,u):
        x=[0]*(k*k)
        for a,b,s in terms:x[a*k+b]+=s
        A.append(x);L.append(l);U.append(u)
    for a in range(k):
        row([(a,a,1)],0,0)
        for b in range(a+1,k):row([(a,b,1),(b,a,1)],3,3)
    for j in range(k):
        for a in range(k):
            for b in range(k):
                if a==b:continue
                x=lo[(a-j)%k][(b-j)%k];y=hi[(a-j)%k][(b-j)%k]
                row([(a,b,1),(j,a,1),(j,b,-1)],-x,3-y)
    r=milp(np.zeros(k*k),integrality=np.ones(k*k),bounds=Bounds(0,3),constraints=LinearConstraint(np.asarray(A),L,U),options={'time_limit':limit})
    if r.x is None:return r.status,None
    d=np.round(r.x).astype(int).reshape(k,k).tolist()
    return r.status,d

def solve(k,v,cap=2):
    h,V,E=exact_graph(k,v,True);V={x:i for i,x in enumerate(sorted(V))};m=len(E);n=len(V)+k*k
    rows=[];cols=[];data=[]
    for i,(s,t,l)in enumerate(E):
        rows.extend((V[s],V[t],len(V)+l));cols.extend((i,i,i));data.extend((1,-1,1))
    A=coo_matrix((data,(rows,cols)),shape=(n,m)).tocsc()
    L=[0]*len(V)+[1]*(k*k);U=L[:];start=time.monotonic();root=((0,)*k,0,0);rounds=0
    while time.monotonic()-start<cap:
        res=milp(np.zeros(m),integrality=np.ones(m),bounds=Bounds(0,1),constraints=LinearConstraint(A,L,U),options={'time_limit':max(0.1,cap-(time.monotonic()-start))})
        rounds+=1
        if res.x is None:return {'status':res.status,'rounds':rounds,'arcs':m}
        chosen=[e for e,x in zip(E,res.x)if x>0.5];assert len(chosen)==k*k
        assert Counter(s for s,t,l in chosen)==Counter(t for s,t,l in chosen)
        assert {l for s,t,l in chosen}==set(range(k*k))
        C=components(chosen)
        if len(C)==1:
            W=makeword(chosen,k);status,d=integer_metric(k,W)
            if d is None:return {'status':'connected average only','W':W,'metric status':status,'rounds':rounds,'arcs':m}
            ok,ct,S=verify_lift(W,k,3,d)
            return {'status':'verified lift'if ok else'actual metric contact disconnected','W':W,'d':d,'contacts':ct,'S':S,'rounds':rounds,'arcs':m}
        # Any selected arc internal to a nonroot vertex set requires some
        # selected outgoing arc. Sum internal ≤ L*sum outgoing.
        for S in C:
            if root in S:continue
            D=[-1 if s in S and t in S else k*k if s in S and t not in S else 0 for s,t,l in E]
            A=vstack([A,coo_matrix([D])]).tocsc();L.append(0);U.append(np.inf)
    return {'status':'cut cap','rounds':rounds,'arcs':m}
if __name__=='__main__':
    source=json.load(open('agent-difference-lp-audit-6-anchor.json'));seen=set();K=Counter();out=[]
    cap=float(sys.argv[1])if len(sys.argv)>1 else 2
    for v in source['survivors']:
        k=6;a=tuple(map(tuple,bounds(v,k)[0]));w=[v[(-i)%k]for i in range(k)];b=tuple(map(tuple,bounds(w,k)[0]));key=min(a,b)
        if key in seen:continue
        seen.add(key);r=solve(k,v,cap);K[str(r['status'])]+=1;out.append([v,r]);print(v,r,flush=True)
    print(K)
    json.dump(out,open('agent-difference-integer-pilot-6.json','w'))
