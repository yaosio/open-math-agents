"""LP relaxation for heuristic prioritization; numerical infeasibility is not
a proof. Every proposed witness is independently checked exactly."""
import json,time,sys,itertools,numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from dbflow_hall_sat import preprocess,graph,classdata
def lp(k,n,V,E,seed=0):
    D,r=preprocess(V,E,k,n)
    if D is None:return None,r,[]
    V,E,cls,true,it,old=D;L=k**n;m=len(E)
    reps={r for r,s in cls.values()};idx={r:i for i,r in enumerate(sorted(reps))};M=len(idx)
    row=[];col=[];val=[];rhs=np.r_[np.ones(L),np.zeros(len(V))]
    for i,(a,b,l,z) in enumerate(E):
        r,s=cls[i];q=idx[r];sgn=(-1 if s else 1)
        row.extend((l,L+a,L+b));col.extend((q,q,q));val.extend((sgn,sgn,-sgn))
        if s:rhs[l]-=1;rhs[L+a]-=1;rhs[L+b]+=1
    A=coo_matrix((val,(row,col)),shape=(L+len(V),M)).tocsr()
    lb=np.zeros(M);ub=np.ones(M)
    for i in true:
        r,s=cls[i]
        if s:ub[idx[r]]=0
        else:lb[idx[r]]=1
    c=np.random.default_rng(seed).random(M)-.5
    ans=linprog(c,A_eq=A,b_eq=rhs,bounds=list(zip(lb,ub)),method='highs',options={'time_limit':8})
    if ans.x is None:return None,('lp-infeasible'if ans.status==2 else 'lp-cap'),[old,m,M,ans.status]
    x=ans.x;near=np.count_nonzero((x>1e-7)&(x<1-1e-7))
    return x,'lp-ok',[old,m,M,int(near),float(np.sum(np.minimum(x,1-x)))]
if __name__=='__main__':
    k=int(sys.argv[1]);limit=int(sys.argv[2]);n=3
    R=json.load(open(f'dbflow-box-rank-{k}.json'));st=time.perf_counter()
    for cnt,c,orb in R[:limit]:
        V,E=graph(k,n,classdata(k,n,c));x,r,stats=lp(k,n,V,E)
        print(c,cnt,r,stats,round(time.perf_counter()-st,3),flush=True)
