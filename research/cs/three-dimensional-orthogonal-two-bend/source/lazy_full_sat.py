"""Exact whole-graph finite SAT via 2n coordinate-compression theorem +
lazy separation: encode route axes/ports/weak coordinates first, add ONLY
the violated geometry predicates. An UNSAT result is globally valid for
the graph, not merely a bounded-grid failure. A cap produces UNKNOWN.
Requires python-sat. No UNSAT claim for an actual degree-six graph here.
"""
from itertools import combinations,product,permutations
from collections import defaultdict
import time,argparse
from pysat.solvers import Solver
from pysat.card import CardEnc
from free_bend_order import Edge,intersection,verify
from forced_ties import tie_classes
from sweep_verify import sweep_verify

def neg(x):return not x if type(x)is bool else -x

class FullSAT:
    def __init__(self,n,es,canonical=False,compact=True,symmetry=True):
        self.n=n;self.es=list(es);self.canonical=canonical;self.compact=compact;self.B=max(1,(2*n-1).bit_length())
        self.nv=0;self.clauses=[];self.cache={};self.bits={};self.stats=defaultdict(int);self.sat=None
        self.shapes=[(i,) for i in range(3)]+list(permutations(range(3),2))+list(permutations(range(3),3))+[(i,j,i) for i in range(3) for j in range(3) if i!=j]
        self.vertex=[tuple(('v',v,i) for i in range(3)) for v in range(n)]
        self.route={};self.choices={};self.ports=defaultdict(list);self.U=defaultdict(list);self.U_signed=defaultdict(list);self.portvar={}
        for p in self.vertex:
            for a in p:self.bitvars(a)
        for u,v in combinations(range(n),2):
            self.add([neg(self.eq(self.vertex[u][i],self.vertex[v][i])) for i in range(3)])
        for e,(u,v) in enumerate(self.es):
            opts=[]
            if compact:
                for vtx in (u,v):
                    pv=[]
                    for i in range(3):
                        for sign in (-1,1):
                            x=self.new();self.portvar[e,vtx,i,sign]=x;pv.append(x);self.ports[vtx,i,sign].append(x)
                    self.amo(pv)
            for s in self.shapes:
                x=self.new();self.choices[e,s]=x;opts.append(x)
                a,b=self.vertex[u],self.vertex[v];cur=list(a);R=[]
                for h,i in enumerate(s):
                    before=tuple(cur)
                    cur[i]=self.fsym(e,i) if len(s)==3 and h==0 and s[0]==s[2] else b[i]
                    R.append((before,tuple(cur),i))
                    self.add([neg(x),neg(self.eq(before[i],cur[i]))])
                for i in range(3):self.add([neg(x),self.eq(cur[i],b[i])])
                self.route[e,s]=R
                if len(s)==3 and s[0]==s[2]:
                    i=s[0];self.U[e,i].append(x)
                    a,b,_=R[0];c,d,_=R[-1]
                    for sign in (-1,1):
                        left=self.lt(a[i],b[i]);right=self.lt(d[i],c[i])
                        self.U_signed[e,i,sign].append(self.land(x,self.portvar[e,u,i,sign],self.portvar[e,v,i,sign]) if compact else self.land(x,left if sign==1 else neg(left),right if sign==1 else neg(right)))
                for vert,link,rev in [(u,R[0],False),(v,R[-1],True)]:
                    a,b,i=link
                    plus=self.lt(b[i],a[i]) if rev else self.lt(a[i],b[i])
                    for sign in (-1,1):
                        if compact:
                            self.add([neg(x),neg(plus) if sign==1 else plus,self.portvar[e,vert,i,sign]])
                        else:
                            port=self.land(x,plus if sign==1 else neg(plus));self.ports[vert,i,sign].append(port)
            self.add(opts)
            self.amo(opts)
        for lits in self.ports.values():self.amo(lits)
        # Each vertex's port per direction capacity 1 already enforced above.
        # Global reflections/permutation: when degree6, fix first incident edge port +x.
        d=[0]*n
        for u,v in self.es:d[u]+=1;d[v]+=1
        # Every fully degree-six connected component needs one same-sign U
        # in each signed axis, by following the port until a directed 2-cycle.
        adj=defaultdict(set)
        for u,v in self.es:adj[u].add(v);adj[v].add(u)
        seen=set()
        for u in range(n):
            if u in seen:continue
            comp={u};stack=[u]
            while stack:
                for v in adj[stack.pop()]:
                    if v not in comp:comp.add(v);stack.append(v)
            seen|=comp
            if all(d[v]==6 for v in comp):
                es_c=[j for j,(a,b) in enumerate(self.es) if a in comp]
                for i in range(3):
                    for sign in (-1,1):self.add([a for j in es_c for a in self.U_signed[j,i,sign]])
        if canonical:
            for i in range(3):
                U=[self.lor(*self.U[j,i]) for j in range(len(self.es))]
                for e in range(len(self.es)):
                    f=self.fsym(e,i)
                    for v in range(n):self.add([neg(U[e]),neg(self.eq(f,self.vertex[v][i]))])
                for e,f in combinations(range(len(self.es)),2):
                    self.add([neg(U[e]),neg(U[f]),neg(self.eq(self.fsym(e,i),self.fsym(f,i)))])
        if self.es and symmetry:
            u=self.es[0][0]
            # Can always permute/reflect axes to send this first edge from u along +x.
            self.add([self.land(self.choices[0,s],self.lt(self.route[0,s][0][0][0],self.route[0,s][0][1][0])) for s in self.shapes if s[0]==0])
    def fsym(self,e,i):return ('f',e,0 if self.compact else i)
    def new(self):
        self.nv+=1;return self.nv
    def add(self,lits):
        if any(type(x)is bool and x for x in lits):return
        xs=set(x for x in lits if type(x)is not bool)
        if any(-x in xs for x in xs):return
        cl=list(xs)
        if self.sat is None:self.clauses.append(cl)
        else:self.sat.add_clause(cl)
    def amo(self,vs):
        vs=[x for x in vs if x is not False]
        if any(x is True for x in vs):
            # no duplicate true expected
            if vs.count(True)>1:self.add([]);return
            for x in vs:
                if x is not True:self.add([neg(x)])
            return
        # small groups; sequential at-most-one
        if len(vs)<=1:return
        cnf=CardEnc.atmost(lits=vs,bound=1,top_id=self.nv,encoding=1)
        self.nv=max(self.nv,cnf.nv)
        for c in cnf.clauses:self.add(c)
    def land(self,*args):
        if any(x is False for x in args):return False
        a=tuple(sorted(set(x for x in args if x is not True)))
        if not a:return True
        if any(-x in a for x in a):return False
        if len(a)==1:return a[0]
        key=('and',a)
        if key not in self.cache:
            z=self.new();self.cache[key]=z
            for x in a:self.add([-z,x])
            self.add([z]+[neg(x) for x in a])
        return self.cache[key]
    def lor(self,*args):return neg(self.land(*(neg(x) for x in args)))
    def bitvars(self,s):
        if s not in self.bits:self.bits[s]=[self.new() for _ in range(self.B)]
        return self.bits[s]
    def xnor(self,a,b):
        if a==b:return True
        key=('xnor',min(a,b),max(a,b))
        if key not in self.cache:
            z=self.new();self.cache[key]=z
            self.add([-z,-a,b]);self.add([-z,a,-b]);self.add([z,a,b]);self.add([z,-a,-b])
        return self.cache[key]
    def eq(self,a,b):
        if a==b:return True
        return self.land(*(self.xnor(x,y) for x,y in zip(self.bitvars(a),self.bitvars(b))))
    def lt(self,a,b):
        if a==b:return False
        key=('lt',a,b)
        if key not in self.cache:
            # Binary most-significant-first recursive comparison.
            z=False
            for x,y in zip(self.bitvars(a),self.bitvars(b)): # little endian
                z=self.lor(self.land(neg(x),y),self.land(self.xnor(x,y),z))
            self.cache[key]=z
        return self.cache[key]
    def outside(self,a,b,p):
        return self.lor(self.land(self.lt(p,a),self.lt(p,b)),self.land(self.lt(a,p),self.lt(b,p)))
    def link_vertex(self,L,p):
        a,b,i=L
        return self.lor(*(neg(self.eq(a[k],p[k])) for k in range(3) if k!=i),self.outside(a[i],b[i],p[i]))
    def link_clear(self,L,M,shared):
        a,b,i=L;c,d,j=M
        if i==j:
            # Closed link disjointness or point contact at allowed common endpoint.
            fixed=[neg(self.eq(a[k],c[k])) for k in range(3) if k!=i]
            left=self.land(*(self.lt(x,y) for x,y in product((a[i],b[i]),(c[i],d[i]))))
            right=self.land(*(self.lt(y,x) for x,y in product((a[i],b[i]),(c[i],d[i]))))
            cond=[*fixed,left,right]
            for v in shared:
                p=self.vertex[v]
                # Closure touch at common endpoint: both links end there and other ends lie opposite.
                for u,w in [(a,b),(b,a)]:
                    for x,y in [(c,d),(d,c)]:
                        same=self.land(*(self.eq(u[k],p[k]) for k in range(3)),*(self.eq(x[k],p[k]) for k in range(3)))
                        opp=self.lor(self.land(self.lt(w[i],p[i]),self.lt(p[i],y[i])),
                                     self.land(self.lt(y[i],p[i]),self.lt(p[i],w[i])))
                        cond.append(self.land(same,opp))
            return self.lor(*cond)
        k=3-i-j
        cond=[neg(self.eq(a[k],c[k])),self.outside(a[i],b[i],c[i]),self.outside(c[j],d[j],a[j])]
        for v in shared:
            p=self.vertex[v];P=list(a);P[i]=c[i]
            cond.append(self.land(*(self.eq(P[z],p[z]) for z in range(3))))
        return self.lor(*cond)
    def decode(self,M):
        val=lambda x:x if type(x)is bool else x in M
        num=lambda a:sum(int(val(x))<<i for i,x in enumerate(self.bits[a]))
        coord=lambda p:tuple(num(x) for x in p)
        pos=[coord(p) for p in self.vertex];shapes=[];routes=[]
        for e in range(len(self.es)):
            s=next(s for s in self.shapes if val(self.choices[e,s]));shapes.append(s)
            routes.append([(coord(a),coord(b)) for a,b,i in self.route[e,s]])
        return pos,shapes,routes
    def refine(self,pos,shapes,R):
        count=0
        for e,((u,v),s,r) in enumerate(zip(self.es,shapes,R)):
            guard=self.choices[e,s]
            if len(r)==3 and intersection(*r[0],*r[2]) is not None:
                self.add([neg(guard),self.link_clear(self.route[e,s][0],self.route[e,s][2],[])])
                count+=1
            for w,p in enumerate(pos):
                if w in (u,v):continue
                for h,(a,b) in enumerate(r):
                    if intersection(a,b,p,p) is not None:
                        self.add([neg(guard),self.link_vertex(self.route[e,s][h],self.vertex[w])]);count+=1
        for e,f in combinations(range(len(self.es)),2):
            shared=set(self.es[e])&set(self.es[f]);s,t=shapes[e],shapes[f]
            # quick box rejection; only refine actual contacts
            A=R[e];B=R[f]
            for h,(a,b) in enumerate(A):
                for k,(c,d) in enumerate(B):
                    if any(max(min(w,x),min(y,z))>min(max(w,x),max(y,z)) for w,x,y,z in zip(a,b,c,d)):continue
                    p=intersection(a,b,c,d)
                    if p is None or any(p==(pos[v],pos[v]) for v in shared):continue
                    self.add([neg(self.choices[e,s]),neg(self.choices[f,t]),self.link_clear(self.route[e,s][h],self.route[f,t][k],shared)])
                    count+=1
        return count
    def refine_ties(self,pos,shapes):
        es=[Edge(u,v,s) for (u,v),s in zip(self.es,shapes)]
        cls=tie_classes(self.n,es)
        if cls is None:return 0 # shape constraints/vertex injectivity already enforce this
        count=0
        for i in range(3):
            groups=defaultdict(list)
            for v in range(self.n):groups[pos[v][i]].append(v)
            for vs in groups.values():
                reps={}
                for v in vs:reps.setdefault(cls[v][i],v)
                if len(reps)<2:continue
                a=next(iter(reps.values()))
                C={v for v in range(self.n) if cls[v][i]==cls[a][i]}
                cross=[e for e,(u,v) in enumerate(self.es) if (u in C)!=(v in C)]
                for b in list(reps.values())[1:]:
                    self.add([neg(self.eq(self.vertex[a][i],self.vertex[b][i]))]+
                             [self.choices[e,s] for e in cross for s in self.shapes if i not in s])
                    count+=1
        return count
    def solve(self,rounds=100,msec_cap=None):
        with Solver(name='cadical153',bootstrap_with=self.clauses) as sat:
            self.sat=sat;start=time.monotonic()
            for j in range(rounds):
                if msec_cap is not None and (time.monotonic()-start)*1000>msec_cap:return 'UNKNOWN',None
                if not sat.solve():return 'UNSAT',None
                pos,shapes,rs=self.decode(set(sat.get_model()))
                if self.canonical:
                    n=self.refine_ties(pos,shapes)
                    if n:self.stats['tie_cuts']+=n
                else:n=0
                e=[Edge(u,v,s) for (u,v),s in zip(self.es,shapes)]
                if sweep_verify(pos,e,rs):
                    if self.canonical and n:continue
                    assert verify(pos,e,rs)
                    self.stats['rounds']=j+1;return 'SAT',(pos,e,rs)
                n=self.refine(pos,shapes,rs);assert n
                self.stats['refinements']+=n;self.stats['rounds']=j+1
            return 'UNKNOWN',None

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--n',type=int,default=5);ap.add_argument('--rounds',type=int,default=100);ap.add_argument('--ms',type=int,default=10000);ap.add_argument('--canonical',action='store_true');ap.add_argument('--original',action='store_true');a=ap.parse_args()
    E=list(combinations(range(a.n),2));assert a.n<=7
    t=time.perf_counter();S=FullSAT(a.n,E,a.canonical,not a.original);print('initial',S.nv,len(S.clauses),flush=True)
    ans,d=S.solve(a.rounds,a.ms);print(ans,dict(S.stats),'vars',S.nv,'sec',time.perf_counter()-t,flush=True)
    if d:print('positions',d[0],'route axes',[e.axes for e in d[1]])
