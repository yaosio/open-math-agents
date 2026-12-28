import json,time,sys
from dfa_cegis import Synth
R=json.load(open('srs-aaa-babb/source/cegis-records.json'))[:132]
# Baseline uses the same exact sample implications and the same SAT engine;
# no canonical state numbering or distinguishing-prefix cuts.
class Baseline(Synth):
    def __init__(self,n,records):
        from pysat.solvers import Solver
        from pysat.formula import IDPool
        self.n=n;self.pool=IDPool();self.sol=Solver(name='glucose42');self.words={};self.positives=set();self.negatives=set();self.implications=set()
        v=self.pool.id
        self.F=[v(('F',i)) for i in range(n)];self.T=[[[v(('T',i,c,j)) for j in range(n)] for c in range(3)] for i in range(n)]
        for i in range(n):
            for c in range(3):self.one(self.T[i][c])
        self.addword('')
        for typ,u,w in records:self.add(typ,u,w)
for cls in [Synth,Baseline]:
    t=time.monotonic();S=cls(9,R);D=S.dfa();print(cls.__name__,len(R),'SAT?',D is not None,'sec',time.monotonic()-t,'stats',S.sol.accum_stats(),flush=True)
