"""Enumerate equitable degree-count quotients for selected cell sizes.
Independent reproduction of board note 3149557's four candidates.
Necessary count: I+Q+Q²-T+Q³-TQ-QT+Q for walks length <=3.
"""
import itertools as it, numpy as np

def quotients(sizes):
    k=len(sizes);rows=[]
    for i,m in enumerate(sizes):
        options=[]
        for r in it.product(range(6),repeat=k):
            if not 4<=sum(r)<=5:continue
            if r[i]>=m or m*r[i]%2:continue
            if any(r[j]>sizes[j] or m*r[j]%sizes[j] for j in range(k) if j!=i):continue
            if sum(r)==4 and any(r[j] and sizes[j]<4 for j in range(k)):pass
            options.append(r)
        rows.append(options)
    q=[]
    def rec():
        i=len(q)
        if i==k:
            M=np.array(q);T=np.diag(M.sum(axis=1));I=np.eye(k,dtype=int)
            if np.any(I+2*M+M@M-T+M@M@M-T@M-M@T<np.array(sizes)[None,:]):return
            # Degree-4 vertices can have at most one degree-4 neighbor.
            deg=M.sum(axis=1)
            if any(deg[i]==4 and sum(M[i,j] for j in range(k) if deg[j]==4)>1 for i in range(k)):return
            # remove equal-sized cell permutations
            perms=[p for p in it.permutations(range(k)) if all(sizes[i]==sizes[p[i]] for i in range(k))]
            a=tuple(map(tuple,M.tolist()))
            if any(tuple(tuple(int(M[p[i],p[j]]) for j in range(k)) for i in range(k))<a for p in perms):return
            yield a
            return
        for r in rows[i]:
            if any(sizes[i]*r[j]!=sizes[j]*q[j][i] for j in range(i)):continue
            q.append(r);yield from rec();q.pop()
    yield from rec()
if __name__=='__main__':
 for q in quotients((6,8,16,24,24)):
    a=np.array(q);T=np.diag(a.sum(axis=1));I=np.eye(5,dtype=int)
    print(q,'\nslack\n',I+2*a+a@a-T+a@a@a-T@a-a@T-np.array((6,8,16,24,24))[None,:])
