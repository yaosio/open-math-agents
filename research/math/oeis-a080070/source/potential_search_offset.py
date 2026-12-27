"""Finite-sample linear searches for nonnegative amortized mark potentials.
Feasibility is only heuristic, not a proof. If no fit, discard feature family."""
import sys,collections,numpy as np
from scipy.optimize import linprog
sys.setrecursionlimit(100000)
from labelled_orbit import M

def features(f):
    c=collections.Counter()
    def rec(f,depth=0,root=False):
        if not f:return 0
        c[('listlen',min(6,len(f)))]+=1
        if root:
            c[('ROOT len',min(8,len(f)))]+=1
        size=0
        for i,(_,ch) in enumerate(f):
            s=1+rec(ch,depth+1)
            size+=s
            phase=(i==0,i==len(f)-1,not ch)
            c[('phase',phase)]+=1
            c[('depth phase',depth%6,phase)]+=1
            c[('size phase',min(8,s),phase)]+=1
            c[('deg phase',min(6,len(ch)),phase)]+=1
            c[('depth',min(depth,8))]+=1
            c[('subsize',min(s,15))]+=1
            if root:
                c[('root child',min(6,len(ch)),phase)]+=1
                c[('root size',min(8,s),phase)]+=1
                c[('root position',min(6,i),phase)]+=1
        return size
    rec(f,root=True)
    # Three boundary spine lengths, histogram of flags encountered there.
    for direction in (0,-1):
        cur=f;d=0
        while cur:
            i=(0 if direction==0 else len(cur)-1);_,ch=cur[i]
            c[('spine length',direction)]+=1
            c[('spine phase',direction,min(d,5),i==0,i==len(cur)-1,not ch)]+=1
            c[('spine deg',direction,min(d,5),min(6,len(ch)))]+=1
            cur=ch;d+=1
    return c

def main(N):
    f=();rows=[];marks=[]
    for n in range(N+1):
        mark=n>0 and not f[-1][1];marks.append(mark)
        rows.append(features(f))
        f=((n+1,()),)+M(f)
    keys=sorted(set().union(*(r.keys() for r in rows)),key=str)
    a=np.array([[r[k] for k in keys] for r in rows],dtype=float)
    start=int(sys.argv[2])if len(sys.argv)>2 else 18
    slack=start-3*sum(marks[:start+1]); print('start',start,'slack',slack)
    b=1-3*np.array(marks[start+1:],dtype=float)
    d=np.diff(a[start:],axis=0)
    # If Q starts at Q_18=0 then Q nonnegative and ΔQ ≤ 1−3I implies H2.
    con=linprog(np.ones(len(keys)),A_ub=np.vstack((d,a[start:start+1])),b_ub=np.r_[b,slack],bounds=(0,None),method='highs')
    print('N',N,'features',len(keys),'exact fit',con.success,con.message)
    if con.success:
        print([(k,v)for k,v in zip(keys,con.x)if v>1e-7])
    # Allow integer constant offset Q_18, and demand it <= initial slack (zero). Same result.
    # Test a weaker fit with arbitrary shifted lower bound via training examples only.
    con=linprog(np.zeros(len(keys)),A_ub=np.vstack((d,-a[start:] + a[start:start+1])),b_ub=np.r_[b,np.full(N-start+1,slack)],bounds=(None,None),method='highs')
    print('signed potential with finite-sample floor',con.success,con.message)
    if con.success:print([(k,v)for k,v in zip(keys,con.x)if abs(v)>1e-7])
if __name__=='__main__':main(int(sys.argv[1]))
