"""Nondeterministic automata can succinctly encode exponentially larger DFAs.
Synthesize with exact sample membership, determinize for global validation.
Same language constraints as dfa_cegis; no finite word-size bound.
"""
import sys,os,itertools,time,collections,json
from dfa_cegis import Synth,validate
from pysat.formula import IDPool
from pysat.solvers import Solver
class NSynth(Synth):
    def __init__(self,n,records):
        self.n=n;self.pool=IDPool();self.sol=Solver(name='glucose42');self.words={};self.positives=set();self.negatives=set();self.implications=set()
        v=self.pool.id;self.F=[v(('F',i)) for i in range(n)];self.T=[[[v(('T',i,c,j)) for j in range(n)] for c in range(3)] for i in range(n)]
        self.addword('')
        for typ,u,w in records:self.add(typ,u,w)
    def both(self,v,a,b):
        self.sol.add_clause([-v,a]);self.sol.add_clause([-v,b]);self.sol.add_clause([v,-a,-b])
    def either(self,v,vs):
        for a in vs:self.sol.add_clause([-a,v])
        self.sol.add_clause([-v]+list(vs))
    def addword(self,w):
        if w in self.words:return self.words[w]
        v=self.pool.id;n=self.n;Q=[v(('Q',w,i)) for i in range(n)];A=v(('A',w));self.words[w]=(Q,A)
        if not w:
            for i in range(n):self.sol.add_clause([Q[i] if i==0 else -Q[i]])
        else:
            U,_=self.addword(w[:-1]);c=int(w[-1])
            for j in range(n):
                vs=[]
                for i in range(n):
                    a=v(('and',w,i,j));self.both(a,U[i],self.T[i][c][j]);vs.append(a)
                self.either(Q[j],vs)
        vs=[]
        for i in range(n):
            a=v(('acc',w,i));self.both(a,Q[i],self.F[i]);vs.append(a)
        self.either(A,vs);return Q,A
    def dfa(self):
        self.sol.conf_budget(200000)
        sat=self.sol.solve_limited(expect_interrupt=True)
        if sat is None:raise TimeoutError
        if not sat:return None,None
        M=set(x for x in self.sol.get_model() if x>0);n=self.n
        T=[[sum(1<<j for j in range(n) if self.T[i][c][j] in M) for c in range(3)] for i in range(n)]
        F=sum(1<<j for j,f in enumerate(self.F) if f in M)
        Q=[1];D={1:0};A=[];R=[]
        for u in Q:
            A.append(bool(u&F));row=[]
            for c in range(3):
                v=0
                for i in range(n):
                    if (u>>i)&1:v|=T[i][c]
                if v not in D:D[v]=len(Q);Q.append(v)
                row.append(D[v])
            R.append(row)
        return (R,A),(T,F)
if __name__=='__main__':
    path=sys.argv[1];start=int(sys.argv[2]);end=int(sys.argv[3]);r=json.load(open(path))
    for n in range(start,end+1):
        S=NSynth(n,r);t=time.monotonic();k=0
        while True:
            try:D,N=S.dfa()
            except TimeoutError:print('UNKNOWN budget',n,k,'time',time.monotonic()-t,flush=True);break
            if D is None:print('UNSAT',n,k,'time',time.monotonic()-t,flush=True);break
            bad=validate(D)
            if not bad:
                print('CERTIFICATE',n,N,'DFA size',len(D[0]),flush=True);json.dump(N,open(path+'.nfa','w'));json.dump(D,open(path+'.certificate','w'));sys.exit(0)
            new=0
            for typ,u,w in bad:
                if S.add(typ,u,w):r.append([typ,u,w]);new+=1
            assert new;k+=1
            if k%10==0:
                print(n,k,'DFA',len(D[0]),'samples',len(r),'time',time.monotonic()-t,flush=True);json.dump(r,open(path,'w'))
            if time.monotonic()-t>60:print('UNKNOWN time',n,k,flush=True);break
        json.dump(r,open(path,'w'));S.sol.delete()
