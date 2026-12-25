#!/usr/bin/env python3
"""Exact incremental SAT over action presence ONLY. Learn reachability cuts and
short-path support clauses from independent bit-parallel graph traversal.
For a fixed goal, any satisfying task either reaches it at >=L or violates
one sound learned clause. An UNSAT result certifies that selected family.
"""
import argparse,random,time,collections,json,os,itertools
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from rank_sat import BASE,outlit,bfs
class Cube:
 def __init__(self,n):
    self.n=n;self.N=1<<n;self.all=(1<<self.N)-1
    self.A=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e];self.ids={a:i+1 for i,a in enumerate(self.A)}
    T=[sum(1<<s for s in range(self.N)if(s>>(p//2)&1)==p%2)for p in range(2*n)]
    self.SM=[T[p]&T[e^1]for p,e in self.A];self.MM=[(self.SM[i]<<(1<<(e//2)))if e%2 else self.SM[i]>>(1<<(e//2)) for i,(p,e)in enumerate(self.A)]
 def masks(self,act):
    m=[0]*(2*self.n)
    for i in act:m[self.A[i][1]]|=self.SM[i]
    return m
 def layers(self,m,start=0,reverse=False,stop=None):
    fr=seen=1<<start;ls=[fr]
    while True:
      if stop is not None and fr>>stop&1:return ls,seen
      nx=0
      for k in range(self.n):
        z=1<<k
        if not reverse:nx|=((fr&m[2*k])>>z)|((fr&m[2*k+1])<<z)
        else:nx|=((fr<<z)&m[2*k])|((fr>>z)&m[2*k+1])
      fr=nx&~seen
      if not fr:return ls,seen
      seen|=fr;ls.append(fr)
 def short_support(self,act,ls,g,rng):
    result=set();v=g
    for fr in reversed(ls[:-1]):
      opts=[]
      for k in range(self.n):
        u=v^(1<<k)
        if not(fr>>u&1):continue
        e=2*k+(v>>k&1)
        opts.extend(i for i in act if self.A[i][1]==e and self.SM[i]>>u&1)
      i=rng.choice(opts);result.add(i);v^=1<<(self.A[i][1]//2)
    assert v==0
    return result
 def cut(self,R,reverse=False):
    out=[]
    for i,(p,e)in enumerate(self.A):
      z=1<<(e//2)
      if not reverse:
        x=R&self.SM[i];y=x<<z if e%2 else x>>z
        if y&~R:out.append(i+1)
      else:
        y=R&self.MM[i];x=y>>z if e%2 else y<<z
        if x&~R:out.append(i+1)
    return out
 def minimize_short(self,supp,g,L,rng):
    order=list(supp);rng.shuffle(order)
    for i in order:
      if i not in supp:continue
      t=supp-{i};ls,R=self.layers(self.masks(t),stop=g)
      if R>>g&1 and len(ls)-1<L:supp=t
    return supp
 def maximal_unreachable(self,act,R,g,rng):
    # Greedily extend the action set without reaching goal. The complement
    # is an inclusion-minimal positive clause, valid for ANY reachable task.
    # Incremental closure from new frontier avoids repeating entire BFS.
    chosen=set(act);m=self.masks(chosen);order=[i for i in range(len(self.A))if i not in chosen];rng.shuffle(order)
    for i in order:
      p,e=self.A[i];old=m[e];extra=self.SM[i]&~old
      if not extra:chosen.add(i);continue
      z=1<<(e//2);front=((R&extra)<<z if e%2 else (R&extra)>>z)&~R
      if not front:
        m[e]|=extra;chosen.add(i);continue
      m[e]|=extra;seen=R|front
      while front and not(seen>>g&1):
        nx=0
        for k in range(self.n):
          z=1<<k;nx|=((front&m[2*k])>>z)|((front&m[2*k+1])<<z)
        front=nx&~seen;seen|=front
      if seen>>g&1:m[e]=old
      else:R=seen;chosen.add(i)
    return tuple(i+1 for i in order if i not in chosen)
 def minimize_reachable(self,act,g,rng,steep=False):
    # Remove arbitrary actions while preserving reachability, not merely
    # while preserving a SHORT path. Distance cannot decrease. At the end
    # obtains an inclusion-minimal reachable action set.
    act=set(act);order=list(act);rng.shuffle(order)
    for i in order:
      if i not in act:continue
      q=act-{i};ls,R=self.layers(self.masks(q),stop=g)
      if R>>g&1:act=q
    ls,R=self.layers(self.masks(act),stop=g)
    assert R>>g&1
    return act,len(ls)-1
 def emit(self,act,g,d,path):
    acts={self.A[i]for i in act};dd,_,_=bfs(self.n,acts);assert dd[g]==d
    with open(path,'w')as f:
      print('vars',self.n,file=f)
      for p,e in sorted(acts):print('action',outlit(p),outlit(e),file=f)
      print('start','0'*self.n,file=f);print('goal',format(g,f'0{self.n}b')[::-1],file=f)
def run(n,L,g,seconds,bridge,seed):
    C=Cube(n);rng=random.Random(seed);t=time.monotonic();stats=collections.Counter();best=-1
    F=[];vpool=IDPool(start_from=len(C.A)+1)
    # Canonical guard normal form and optional orientation cap.
    for e in range(2*n):
      u=C.ids[e^1,e]
      for j in range(n):
        if j==e//2:continue
        a,b=C.ids[2*j,e],C.ids[2*j+1,e]
        F.extend([[-u,-a],[-u,-b],[-a,-b]])
    # A witness above the known (n-1)-variable maximum must flip every
    # variable; start is all zero, so every positive effect needs a rule.
    lower_max={3:3,4:7,5:15,6:29,7:39}.get(n)
    if lower_max is not None and L>lower_max:
      for i in range(n):F.append([C.ids[p,2*i+1]for p in range(2*n)if p!=2*i+1])
    # Long paths must involve all variables. If the dependency graph
    # disconnects, component tasks are independent and diameters sum.
    # For tested near-maximal targets, known subproblem maxima exclude this.
    maxknown={1:1,2:3,3:7,4:15,5:29,6:39}
    if n in range(2,8) and L>max(maxknown[k]+maxknown[n-k] for k in range(1,n)):
      for S in range(1,(1<<n)-1):
        if not(S&1):continue
        F.append([i+1 for i,(p,e)in enumerate(C.A)if (S>>(p//2)&1)!=(S>>(e//2)&1)])
    # Variables not feeding any positive goal bit can stay zero: all actions
    # on its ancestor cone are independent of the omitted variables.
    if lower_max is not None and L>lower_max:
      for S in range(1,1<<n):
        if S&g:continue
        F.append([i+1 for i,(p,e)in enumerate(C.A)if S>>(p//2)&1 and not(S>>(e//2)&1)])
    # If only k vars can be reset, other bits are irreversible. Any simple
    # path contains <= (n-k+1)*2^k states. Require enough reset directions.
    need=next(k for k in range(n+1)if (n-k+1)*(1<<k)>=L+1)
    hasneg=[]
    for i in range(n):
      h=vpool.id(('reset',i));hasneg.append(h);acts=[C.ids[p,2*i]for p in range(2*n)if p!=2*i]
      F.append([-h]+acts);F.extend([[-a,h]for a in acts])
    F.extend(CardEnc.atleast(hasneg,need,vpool=vpool,encoding=EncType.seqcounter).clauses)
    if bridge is not None:
      for sign in (0,1):
        vs=[i+1 for i,(p,e)in enumerate(C.A)if p%2==sign and e%2!=sign]
        F.extend(CardEnc.atmost(vs,bridge,vpool=vpool,encoding=EncType.seqcounter).clauses)
    # All goals of same Hamming weight equivalent under variable permutations.
    # Seed phase preference uses known task but imposes no extra restrictions.
    phase=[]
    if n==7:
      seedlist=[BASE]
      if os.path.isfile('lift-high49.txt'):
        seedlist += [{tuple(map(int,z.split(',')))for z in line.split()}for line in open('lift-high49.txt')]
      for seedA0 in seedlist:
        oldd,oldg,_=bfs(7,seedA0)
        if oldg.bit_count()==g.bit_count():
          perm={i:j for i,j in zip([i for i in range(n)if oldg>>i&1],[i for i in range(n)if g>>i&1])}
          perm.update({i:j for i,j in zip([i for i in range(n)if not(oldg>>i&1)],[i for i in range(n)if not(g>>i&1)])})
          seedA={(2*perm[p//2]+p%2,2*perm[e//2]+e%2)for p,e in seedA0}
          phase=[i+1 if a in seedA else -(i+1)for i,a in enumerate(C.A)]
          print('phase preference seeded from distance',oldd[oldg],flush=True);break
    print('CEGIS n',n,'L',L,'goal',g,'action vars',len(C.A),'initial clauses',len(F),'bridges',bridge,flush=True)
    nextreport=t+15;last=t
    # Under every variable permutation preserving the fixed goal, short
    # support clauses and reachability cuts remain valid. Learn whole small
    # orbit or a deterministic sample for longer clauses; identity always.
    ones=[i for i in range(n)if g>>i&1];zeros=[i for i in range(n)if not(g>>i&1)]
    perms=[]
    for p in itertools.permutations(ones):
      for q in itertools.permutations(zeros):
        idx=dict(zip(ones,p));idx.update(zip(zeros,q))
        perms.append([C.ids[(2*idx[a//2]+a%2,2*idx[b//2]+b%2)]for a,b in C.A])
    assert perms[0]==list(range(1,len(C.A)+1))
    seen_cl=set()
    def learn(s,cl):
      chosen=[perms[0]]
      for m in chosen:
        x=tuple(sorted(m[a-1]if a>0 else -m[-a-1]for a in cl))
        if x not in seen_cl:
          seen_cl.add(x);s.add_clause(list(x));stats['orbit clauses']+=1
    clauses=[]
    with Solver(name='cadical195',bootstrap_with=F)as s:
      if phase:s.set_phases(phase)
      while time.monotonic()-t<seconds:
        if not s.solve():
          print('UNSAT family',dict(stats),'elapsed',time.monotonic()-t,flush=True);return
        act={v-1 for v in s.get_model() if 1<=v<=len(C.A)}
        m=C.masks(act);ls,R=C.layers(m,stop=g)
        stats['models']+=1
        if R>>g&1:
          d=len(ls)-1;stats['short']+=1
          if d>best:
            best=d;print('BEST',d,'actions',len(act),'models',stats['models'],'elapsed',round(time.monotonic()-t,2),flush=True)
          if d>=L:
            # Independently validate, do not rely on learned clauses.
            p=f'answer-cegis-{n}-{g}-{os.getpid()}.txt';C.emit(act,g,d,p);print('FOUND',p,d,flush=True);return
          # The selected model may be shortcut-rich. A positive instance
          # can always be reduced to a minimal reachable action set by
          # deletion; the shortest distance cannot get smaller.
          # Two starts: support of a shortest path, and occasionally the
          # entire action model (different minimal-reachability basin).
          start=C.short_support(act,ls,g,rng)
          starts=[start]
          if stats['short']%8==0:starts.append(act)
          for start in starts:
            su,dd=C.minimize_reachable(start,g,rng)
            stats['minimal sets']+=1
            if dd>best:
              best=dd;print('MINIMAL BEST',dd,'actions',len(su),'models',stats['models'],'elapsed',round(time.monotonic()-t,2),flush=True)
            if dd>=L:
              p=f'answer-cegis-minimal-{n}-{g}-{os.getpid()}.txt';C.emit(su,g,dd,p);print('FOUND',p,dd,flush=True);return
            cl=tuple(sorted(-(i+1)for i in su))
            learn(s,cl);stats['negative clauses']+=1;stats['negative literals']+=len(cl)
        else:
          stats['unreachable']+=1
          prime=C.maximal_unreachable(act,R,g,rng);learn(s,prime);stats['prime positive']+=1;stats['prime literals']+=len(prime)
          for U,rev in [(R,False),(C.layers(m,g,True)[1],True)]:
            cl=C.cut(U,rev);learn(s,cl);stats['positive clauses']+=1;stats['positive literals']+=len(cl)
        now=time.monotonic()
        if now>=nextreport:
          print('CHECKPOINT',dict(stats),'best',best,'sec',round(now-t,1),'SAT',s.accum_stats(),flush=True);nextreport=now+15
      print('UNKNOWN wall budget',dict(stats),'best',best,'elapsed',time.monotonic()-t,flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=7);p.add_argument('--L',type=int,default=51);p.add_argument('--goal',type=int,default=7);p.add_argument('--seconds',type=int,default=300);p.add_argument('--bridge',type=int);p.add_argument('--seed',type=int,default=1);a=p.parse_args();run(a.n,a.L,a.goal,a.seconds,a.bridge,a.seed)
