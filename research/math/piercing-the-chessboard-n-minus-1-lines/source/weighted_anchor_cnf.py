"""Exact necessary color-block constraints from a tight weighted chain.
Separated local cores require disjoint sets of colors. If their weights sum
to p then all p colors partition into those blocks; each color in a block
must hit at least one point of its core. No need for a p-point reference
chain. Generates necessary DIMACS, independently replayable UNSAT proof.
"""
import sys,re,ast,itertools,json
from weighted_geometric_chain import weighted
from reference_pair_cnf import comparable,feasible
if __name__=='__main__':
    m=re.search(r'RANK-TEST SURVIVOR actual traces (\d+) (\d+) (\[[0-9, ]+\])',open(sys.argv[1]).read())
    n,k=map(int,m.groups()[:2]);p=n-2-k;M=0
    for x in ast.literal_eval(m.group(3)):M|=x
    U={(x,y) for y in range(n) for x in range(n) if not M>>(y*n+x)&1}
    z,cert,_,_=weighted(U,n,int(sys.argv[3]) if len(sys.argv)>3 else 6)
    assert z==p,(z,p)
    V=sorted(U);N=len(V);blocks=[];owner={};C=[];D=[]
    for a,(Q,w) in enumerate(cert):
        blocks += [Q]*w
        for v in Q:owner[v]=a
    assert len(blocks)==p
    def lit(i,j):return i*p+j+1
    for i,v in enumerate(V):
        choices=[]
        for j,Q in enumerate(blocks):
            if v in owner:
                if v in Q:choices.append(j)
            elif any(not comparable(v,a) for a in Q):choices.append(j)
        D.append(choices);C.append([lit(i,j) for j in choices])
        for j,l in itertools.combinations(choices,2):C.append([-lit(i,j),-lit(i,l)])
        for j in range(p):
            if j not in choices:C.append([-lit(i,j)])
    for i,j in itertools.combinations(range(N),2):
        a,b=V[i],V[j]
        for k in set(D[i])&set(D[j]):
            if comparable(a,b) or not any(feasible((a,b,c)) for c in blocks[k]):
                C.append([-lit(i,k),-lit(j,k)])
    with open(sys.argv[2],'w') as f:
        f.write(f'p cnf {N*p} {len(C)}\n')
        for c in C:f.write(' '.join(map(str,c))+' 0\n')
    print('tight weighted chain weights',[w for Q,w in cert],'average domain',sum(map(len,D))/N,'vars',N*p,'clauses',len(C))
    json.dump({'n':n,'p':p,'cores':[(Q,w) for Q,w in cert]},open(sys.argv[2]+'.weights.json','w'))
