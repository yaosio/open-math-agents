"""Synthesize a cyclic labeled graph closed under crossing transducer.
Global sufficient certificate: 2-edges strictly ascend, 000 has a loop
at every vertex, and a function h maps each input block path
2^m b to an output path 0^a(b+1) with a=(b-m) mod3.
Extra zero triples can be inserted at the mapped start. This is *not*
the permutation/morphism certificate with a single functional 0 edge.
"""
import sys,itertools,time,json
sys.path.insert(0,'/tmp/nash-pysat')
from pysat.solvers import Solver
from pysat.formula import IDPool
N=int(sys.argv[1]);p=IDPool();s=Solver(name='glucose42')
def var(*k):return p.id(k)
def mat(name):return [[var(name,i,j) for j in range(N)] for i in range(N)]
def either(v,vs):
    for a in vs:s.add_clause([-a,v])
    s.add_clause([-v]+list(vs))
def both(v,a,b):
    s.add_clause([-v,a]);s.add_clause([-v,b]);s.add_clause([v,-a,-b])
def prod(A,B,name):
    C=mat(name)
    for i,j in itertools.product(range(N),repeat=2):
        z=[]
        for k in range(N):
            v=var(name,'and',i,j,k);both(v,A[i][k],B[k][j]);z.append(v)
        either(C[i][j],z)
    return C
def transpose(A):return list(map(list,zip(*A)))
A,B,C=map(mat,['A','B','C']);I=mat('I');H=mat('H')
for i in range(N):
    s.add_clause(H[i])
    for a,b in itertools.combinations(H[i],2):s.add_clause([-a,-b])
    for j in range(N):
        s.add_clause([I[i][j] if i==j else -I[i][j]])
        if j<=i:s.add_clause([-C[i][j]])
# 0^3 can return at each state, and some 1 loop (pure 1 and repeated 0001 seeds)
s.add_clause([B[i][i] for i in range(N)])
A2=prod(A,A,'A2');A3=prod(A2,A,'A3')
for i in range(N):s.add_clause([A3[i][i]])
F={}
for b,M in enumerate([B,C]):
    for a,P in enumerate([I,A,A2]):
        R=prod(P,M,f'out{a}{b}')
        F[a,b]=prod(prod(H,R,f'Hout{a}{b}'),transpose(H),f'pre{a}{b}')
P=I
for m in range(N):
    for b,L in enumerate([A,B]):
        R=prod(P,L,f'in{m}{b}')
        Q=F[(b-m)%3,b]
        for i,j in itertools.product(range(N),repeat=2):s.add_clause([-R[i][j],Q[i][j]])
    P=prod(P,C,f'C{m+1}')
print('N',N,'vars',s.nof_vars(),'clauses',s.nof_clauses(),flush=True)
t=time.monotonic()
# Hard work cap, no unbounded brute.
s.conf_budget(300000)
sat=s.solve_limited(expect_interrupt=True);print('verdict',sat,'sec',time.monotonic()-t,flush=True)
if sat:
    M=set(i for i in s.get_model() if i>0)
    D=[[[int(v in M) for v in row] for row in Z] for Z in [A,B,C,H]]
    print('CERTIFICATE',json.dumps(D),flush=True);json.dump(D,open(f'cyclic-graph-{N}.json','w'))
