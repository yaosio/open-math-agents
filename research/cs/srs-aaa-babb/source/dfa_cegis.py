"""Exact regular inductive invariant synthesis for cyclic ternary crossing traces.
A candidate DFA is validated over ALL words by finite product reachability,
including arbitrary triple-zero insertions. No length cut in the verifier.
Uses SAT only to synthesize candidates; SAT output never trusted as proof.
"""
import sys,os,json,time,itertools,collections
sys.path.insert(0,'/tmp/nash-pysat')
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc
def run(D,w,s=0):
    T,F=D
    for c in w:s=T[s][int(c)]
    return s
def accept(D,w):return D[1][run(D,w)]
def seed_bad(D):
    # all nonempty products of blocks 0^(3k)1
    T,F=D; seen={(0,False):''}; q=collections.deque(seen)
    while q:
        (i,last)=q.popleft();w=seen[i,last]
        if last and not F[i]:return w
        for j,v,k in [(run(D,'000',i),'000',False),(T[i][1],'1',True)]:
            if (j,k) not in seen:seen[j,k]=w+v;q.append((j,k))
def target_bad(D):
    T,F=D;seen=set();p=T[0][2];w='2'
    while p not in seen:
        if F[p]:return w
        seen.add(p);p=T[p][2];w+='2'
def pair_reach(D,a,b):
    T,F=D; q=collections.deque([(a,b)]); seen={(a,b):''}
    while q:
        (i,j)=q.popleft();w=seen[i,j]
        for c in range(3):
            z=(T[i][c],T[j][c])
            if z not in seen:seen[z]=w+str(c);q.append(z)
    return seen
def rotation_bad(D,limit=8):
    T,F=D;N=len(T);ret=[]
    # x takes 0 to p and r to rejected t; y takes p to accepted u and 0 to r
    pairs={(a,b):pair_reach(D,a,b) for a in range(N) for b in range(N)}
    for p,r in itertools.product(range(N),repeat=2):
        xs=[w for (u,v),w in pairs[0,r].items() if u==p and not F[v]]
        ys=[w for (u,v),w in pairs[p,0].items() if F[u] and v==r]
        if xs and ys:
            x=min(xs,key=len);y=min(ys,key=len);assert accept(D,x+y) and not accept(D,y+x)
            ret.append((x+y,y+x))
    return sorted(set(ret),key=lambda z:len(z[0]))[:limit]
def image_bad(D,limit=12):
    T,F=D;ret=[]
    q=collections.deque([(0,0,0,True)]);seen={(0,0,0,True):('','')}
    while q:
        p,r,m,bd=q.popleft();x,y=seen[p,r,m,bd]
        if bd and F[p] and not F[r]:
            ret.append((x,y))
            if len(ret)>=limit:return ret
        # consume one further 2, no output until we see b
        z=T[p][2],r,(m+1)%3,False
        if z not in seen:seen[z]=(x+'2',y);q.append(z)
        for b in (0,1):
            a=(b-m)%3;s=run(D,'0'*a,r);zseen=set()
            # arbitrary a+3k output zeros; only finite new DFA states
            while s not in zseen:
                zseen.add(s);z=T[p][b],T[s][b+1],0,True
                if z not in seen:seen[z]=(x+str(b),y+'0'*a+str(b+1));q.append(z)
                a+=3;s=run(D,'000',s)
    return ret
class Synth:
    def __init__(self,n,records):
        self.n=n;self.pool=IDPool();self.sol=Solver(name='glucose42');self.words={};self.positives=set();self.negatives=set();self.implications=set()
        v=self.pool.id
        self.F=[v(('F',i)) for i in range(n)];self.T=[[[v(('T',i,c,j)) for j in range(n)] for c in range(3)] for i in range(n)]
        for i in range(n):
            for c in range(3):self.one(self.T[i][c])
        # Canonical breadth-first numbering of reachable states (unused states may pad).
        for j in range(2,n):
            for k in range(3*n):
                i,c=divmod(k,3)
                self.sol.add_clause([-self.T[i][c][j]]+[self.T[l//3][l%3][j-1] for l in range(k)])
        self.addword('')
        for typ,u,w in records:self.add(typ,u,w)
        self.distinguished=set()
        self.propagate()
    def one(self,vs):
        self.sol.add_clause(vs)
        for a,b in itertools.combinations(vs,2):self.sol.add_clause([-a,-b])
    def addword(self,w):
        if w in self.words:return self.words[w]
        v=self.pool.id;n=self.n
        Q=[v(('Q',w,i)) for i in range(n)];A=v(('A',w));self.one(Q);self.words[w]=(Q,A)
        if not w:self.sol.add_clause([Q[0]])
        else:
            U,_=self.addword(w[:-1]);c=int(w[-1])
            for i in range(n):
                for j in range(n):self.sol.add_clause([-U[i],-self.T[i][c][j],Q[j]])
        for i in range(n):
            self.sol.add_clause([-Q[i],-self.F[i],A]);self.sol.add_clause([-Q[i],self.F[i],-A])
        return Q,A
    def add(self,typ,u,w=None):
        if typ=='+':
            if u in self.positives:return False
            self.positives.add(u);self.sol.add_clause([self.addword(u)[1]])
        elif typ=='-':
            if u in self.negatives:return False
            self.negatives.add(u);self.sol.add_clause([-self.addword(u)[1]])
        else:
            if (u,w) in self.implications:return False
            self.implications.add((u,w));self.sol.add_clause([-self.addword(u)[1],self.addword(w)[1]])
        return True
    def propagate(self):
        P=set(self.positives);N=set(self.negatives)
        while True:
            k=len(P)+len(N)
            for u,w in self.implications:
                if u in P:P.add(w)
                if w in N:N.add(u)
            if len(P)+len(N)==k:break
        for w in P:self.sol.add_clause([self.addword(w)[1]])
        for w in N:self.sol.add_clause([-self.addword(w)[1]])
        # If common continuation has opposite forced membership, prefix states differ.
        A=collections.defaultdict(set);B=collections.defaultdict(set)
        for u in P:
            for k in range(len(u)+1):A[u[k:]].add(u[:k])
        for u in N:
            for k in range(len(u)+1):B[u[k:]].add(u[:k])
        for tail in A.keys() & B.keys():
            for u,w in itertools.product(A[tail],B[tail]):
                a,b=sorted((u,w))
                if (a,b) in self.distinguished:continue
                self.distinguished.add((a,b))
                U,_=self.addword(a);W,_=self.addword(b)
                for i in range(self.n):self.sol.add_clause([-U[i],-W[i]])
    def dfa(self):
        if not self.sol.solve():return None
        M=set(x for x in self.sol.get_model() if x>0)
        return [[next(j for j in range(self.n) if self.T[i][c][j] in M) for c in range(3)] for i in range(self.n)],[f in M for f in self.F]
def validate(D):
    a=seed_bad(D);b=target_bad(D);r=rotation_bad(D);t=image_bad(D)
    return ([('+',a,None)] if a is not None else [])+([('-',b,None)] if b is not None else [])+[('>',x,y) for x,y in r+t]
if __name__=='__main__':
    path=sys.argv[1] if len(sys.argv)>1 else 'srs-aaa-babb/source/cegis-records.json'
    start=int(sys.argv[2]) if len(sys.argv)>2 else 2
    maxn=int(sys.argv[3]) if len(sys.argv)>3 else 9
    records=json.load(open(path)) if os.path.exists(path) else [[s,w,None] for s,c in [('+','1'),('-','2')] for w in [c*k for k in range(1,12)]]
    t0=time.monotonic()
    for n in range(start,maxn+1):
        S=Synth(n,records);t1=time.monotonic();k=0
        while True:
            D=S.dfa()
            if D is None:print('UNSAT rules',n,'iterations',k,'samples',len(records),'sec',time.monotonic()-t1,flush=True);break
            bad=validate(D)
            if not bad:
                print('CERTIFICATE',n,D,flush=True)
                json.dump(D,open(path+'.certificate','w'));sys.exit(0)
            new=0
            for typ,u,w in bad:
                if S.add(typ,u,w):records.append([typ,u,w]);new+=1
            assert new
            S.propagate()
            k+=1
            if k%50==0:
                json.dump(records,open(path,'w'));print('states',n,'iter',k,'samples',len(records),'prefix nodes',len(S.words),'elapsed',time.monotonic()-t1,flush=True)
            if k>=5000 or time.monotonic()-t1>90:
                print('UNRESOLVED bound',n,'iter',k,flush=True);break
        json.dump(records,open(path,'w'));S.sol.delete()
