"""Exact shape realization via coordinate-comparison SAT.
Uses forced equality classes, no grid bound or numerical placement search.
Python package python-sat required. Each model is a strict order of coordinate
symbols; if lazy transitivity is used, all learned triangle clauses are exact.
"""
from itertools import combinations,product
from collections import defaultdict
import time
from pysat.solvers import Solver
from forced_ties import tie_classes,cubic_diagonal
from free_bend_order import Edge,route,verify
from sweep_verify import sweep_verify

def neg(x):
    return not x if type(x) is bool else -x

class ShapeSAT:
    def __init__(self,n,edges,signs=None,lazy=True):
        self.n=n;self.edges=edges;self.clauses=[];self.var={};self.names=[];self.lazy=lazy
        self.cls=tie_classes(n,edges);self.stats=defaultdict(int);self.pos=None
        if self.cls is None:self.clauses=[[]];return
        self.vert=[tuple((0,self.cls[v][i]) for i in range(3)) for v in range(n)]
        self.syms=[set(p[i] for p in self.vert) for i in range(3)]
        self.R=[]
        for j,e in enumerate(edges):
            if not 1<=len(e.axes)<=3 or any(i==k for i,k in zip(e.axes,e.axes[1:])):
                self.clauses.append([]);return
            a,b=self.vert[e.u],self.vert[e.v];cur=list(a);rs=[]
            for h,i in enumerate(e.axes):
                before=tuple(cur)
                if len(e.axes)==3 and h==0 and i==e.axes[2]:
                    cur[i]=(1,j);self.syms[i].add(cur[i])
                else:cur[i]=b[i]
                if before[i]==cur[i]:self.clauses.append([]);return
                rs.append((before,tuple(cur),i))
            if tuple(cur)!=b:self.clauses.append([]);return
            self.R.append(rs)
        # Construct comparisons lazily in clauses but ensure all symbols pair vars exist for decoding.
        for i in range(3):
            self.syms[i]=sorted(self.syms[i])
            for a,b in combinations(self.syms[i],2):self.lt(i,a,b)
        if not lazy:
            for i in range(3):
                for a,b,c in combinations(self.syms[i],3):self.triangle(i,a,b,c)
        # Signed ports and local injectivity.
        ports=defaultdict(list)
        for j,e in enumerate(edges):
            R=self.R[j]
            for v,L,rev in [(e.u,R[0],False),(e.v,R[-1],True)]:
                a,b,i=L
                val=self.lt(i,b[i],a[i]) if rev else self.lt(i,a[i],b[i])
                ports[v,i].append(val)
                if signs and (j,v) in signs:self.add([val if signs[j,v]>0 else neg(val)])
        for p in ports.values():
            if len(p)>2:self.add([])
            if len(p)==2:self.add(p);self.add([neg(x) for x in p])
        # Vertex avoidance constraints.
        for j,e in enumerate(edges):
            for v,p in enumerate(self.vert):
                if v in (e.u,e.v):continue
                for a,b,i in self.R[j]:
                    if any(p[k]!=a[k] for k in range(3) if k!=i):continue
                    self.stats['vertex_constraint']+=1
                    self.outside(i,a[i],b[i],p[i])
        # Fixed-coordinate filtration: only potentially equal fixed coordinates qualify.
        for j,k in combinations(range(len(edges)),2):
            e,f=edges[j],edges[k];shared=set((e.u,e.v))&set((f.u,f.v))
            for L,M in product(self.R[j],self.R[k]):
                self.link_disjoint(L,M,shared)
    def add(self,lits):
        if any(type(x)is bool and x for x in lits):return
        xs=set(x for x in lits if type(x)is not bool)
        if any(-x in xs for x in xs):return
        self.clauses.append(list(xs))
    def lt(self,i,a,b):
        if a==b:return False
        rev=a>b
        if rev:a,b=b,a
        k=(i,a,b)
        if k not in self.var:
            self.var[k]=len(self.names)+1;self.names.append(k)
        return -self.var[k] if rev else self.var[k]
    def triangle(self,i,a,b,c):
        A=self.lt(i,a,b);B=self.lt(i,b,c);C=self.lt(i,c,a)
        self.add([neg(A),neg(B),neg(C)]);self.add([A,B,C])
    def outside(self,i,a,b,p):
        for x,y in [(a,b),(b,a)]:
            self.add([neg(self.lt(i,x,y)),self.lt(i,p,x),self.lt(i,y,p)])
    def link_disjoint(self,L,M,shared):
        a,b,i=L;c,d,j=M
        if i==j:
            if any(a[k]!=c[k] for k in range(3) if k!=i):return
            # Parallel links sharing one endpoint, if it is an actual common
            # incident vertex, are already forced opposite by the port clauses.
            if any(self.vert[v] in (a,b) and self.vert[v] in (c,d) for v in shared):return
            self.stats['parallel_constraint']+=1
            for x,y in [(a[i],b[i]),(b[i],a[i])]:
                for u,v in [(c[i],d[i]),(d[i],c[i])]:
                    self.add([neg(self.lt(i,x,y)),neg(self.lt(i,u,v)),self.lt(i,y,u),self.lt(i,v,x)])
        else:
            z=3-i-j
            if a[z]!=c[z]:return
            P=list(a);P[i]=c[i]
            if any(tuple(P)==self.vert[v] for v in shared):return
            self.stats['cross_constraint']+=1
            for x,y in [(a[i],b[i]),(b[i],a[i])]:
                for u,v in [(c[j],d[j]),(d[j],c[j])]:
                    self.add([neg(self.lt(i,x,y)),neg(self.lt(j,u,v)),self.lt(i,c[i],x),self.lt(i,y,c[i]),self.lt(j,a[j],u),self.lt(j,v,a[j])])
    def solve(self,limit_rounds=100):
        if [] in self.clauses:return 'UNSAT',None
        with Solver(name='cadical153',bootstrap_with=self.clauses) as sat:
            for rnd in range(limit_rounds):
                if not sat.solve():return 'UNSAT',None
                signs=set(sat.get_model())
                def val(a):return a if type(a)is bool else a in signs
                bad=0;rank=[]
                for i in range(3):
                    # tournament rank valid iff every earlier-later comparison is consistent.
                    sy=self.syms[i]
                    ordered=sorted(sy,key=lambda v:sum(val(self.lt(i,u,v)) for u in sy))
                    rank.append({v:j for j,v in enumerate(ordered)})
                    if all(val(self.lt(i,a,b)) for a,b in combinations(ordered,2)):continue
                    for a,b,c in combinations(sy,3):
                        A,B,C=(self.lt(i,a,b),self.lt(i,b,c),self.lt(i,c,a))
                        v=[val(A),val(B),val(C)]
                        if all(v):sat.add_clause([neg(A),neg(B),neg(C)]);bad+=1
                        elif not any(v):sat.add_clause([A,B,C]);bad+=1
                self.stats['rounds']=rnd+1;self.stats['triangle_clauses']+=bad
                if bad:continue
                def fromsym(p):return tuple(rank[i][s] for i,s in enumerate(p))
                pos=[fromsym(p) for p in self.vert]
                R=[[(fromsym(a),fromsym(b)) for a,b,_ in es] for es in self.R]
                assert sweep_verify(pos,self.edges,R) and verify(pos,self.edges,R)
                return 'SAT',(pos,R)
            return 'UNKNOWN',None

if __name__=='__main__':
    # Known diagonal-shape graph, but original positions are NOT passed to SAT.
    for n in [10,20,40]:
        _,E,_=cubic_diagonal(n)
        t=time.perf_counter();S=ShapeSAT(n,E,lazy=True);ans,d=S.solve();sec=time.perf_counter()-t
        assert ans=='SAT'
        print(f"n={n} edges={len(E)} shape SAT vars={len(S.var)} initial_clauses={len(S.clauses)} time={sec:.3f}s {dict(S.stats)}",flush=True)
    # Four forced equalities duplicate a point: structurally UNSAT shape.
    E=[Edge(0,1,(0,)),Edge(1,2,(1,)),Edge(0,2,(2,))]
    S=ShapeSAT(3,E);assert S.solve()[0]=='UNSAT'
    print('incompatible triangle of three straight axis links: exact UNSAT')
