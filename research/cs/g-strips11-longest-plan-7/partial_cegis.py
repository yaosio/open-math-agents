"""Exact action-only CEGIS for a hard partial goal; minimal reachability cones.
A short support ending in ANY matching completion excludes all its supersets.
An unreachable cut separates start from ALL matching completions.
Every successful candidate is independently full BFS checked for the actual
51-move target; otherwise retained as a hard partial-goal seed.
"""
import argparse,random,time,collections,os
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from cut_cegis import Cube
from rank_sat import BASE,bfs,outlit
class PCube(Cube):
    def layers_set(self,m,startset,reverse=False,stopset=None):
        fr=seen=startset;ls=[fr]
        while True:
            if stopset is not None and fr&stopset:return ls,seen
            nx=0
            for k in range(self.n):
                z=1<<k
                if not reverse:nx|=((fr&m[2*k])>>z)|((fr&m[2*k+1])<<z)
                else:nx|=((fr<<z)&m[2*k])|((fr>>z)&m[2*k+1])
            fr=nx&~seen
            if not fr:return ls,seen
            seen|=fr;ls.append(fr)
    def minimal(self,act,G,rng):
        act=set(act);seq=list(act);rng.shuffle(seq)
        for i in seq:
            a=act-{i};ls,R=self.layers_set(self.masks(a),1,stopset=G)
            if R&G:act=a
        ls,R=self.layers_set(self.masks(act),1,stopset=G)
        assert R&G
        return act,len(ls)-1
def run(n,mask,bits,L,seconds,seed):
 C=PCube(n);rng=random.Random(seed);G=sum(1<<u for u in range(C.N)if u&mask==bits)
 A=C.A;ids=C.ids;F=[];V=IDPool(start_from=len(A)+1)
 for e in range(2*n):
    z=ids[e^1,e]
    for j in range(n):
      if j==e//2:continue
      x,y=ids[2*j,e],ids[2*j+1,e];F.extend([[-z,-x],[-z,-y],[-x,-y]])
 known={1:1,2:3,3:7,4:15,5:29,6:39}
 if n<=7 and L>known[n-1]:
    for i in range(n):F.append([ids[p,2*i+1]for p in range(2*n)if p!=2*i+1])
    for S in range(1,1<<n):
      if not S&bits:F.append([i+1 for i,(p,e)in enumerate(A)if(S>>(p//2)&1)and not(S>>(e//2)&1)])
 if n<=7 and L>max(known[k]+known[n-k]for k in range(1,n)):
    for S in range(1,(1<<n)-1):
      if S&1:F.append([i+1 for i,(p,e)in enumerate(A)if(S>>(p//2)&1)!=(S>>(e//2)&1)])
 need=next(k for k in range(n+1)if(n-k+1)*(1<<k)>=L+1)
 reset=[]
 for i in range(n):
    h=V.id(('reset',i));reset.append(h);rs=[ids[p,2*i]for p in range(2*n)if p!=2*i];F.append([-h]+rs);F.extend([[-a,h]for a in rs])
 F.extend(CardEnc.atleast(reset,need,vpool=V,encoding=EncType.seqcounter).clauses)
 phase=[]
 if n==7 and mask==15 and bits==3 and os.path.isfile('lift-high49.txt'):
    old={tuple(map(int,z.split(',')))for z in open('lift-high49.txt').readline().split()}
    oldmask=46;oldbits=34;perm={}
    for role in range(3):
      a=[i for i in range(n)if(0 if not(oldmask>>i&1)else 1+(oldbits>>i&1))==role]
      b=[i for i in range(n)if(0 if not(mask>>i&1)else 1+(bits>>i&1))==role]
      perm.update(zip(a,b))
    seedA={(2*perm[p//2]+p%2,2*perm[e//2]+e%2)for p,e in old}
    phase=[i+1 if a in seedA else -(i+1)for i,a in enumerate(A)]
 t=time.monotonic();stats=collections.Counter();best=0;seen=set()
 def add(s,cl):
    k=tuple(sorted(cl))
    if k not in seen:seen.add(k);s.add_clause(cl)
 print('partial CEGIS n',n,'mask',mask,'bits',bits,'L',L,'vars',len(A),'initial clauses',len(F),flush=True)
 with Solver(name='cadical195',bootstrap_with=F)as s:
    if phase:s.set_phases(phase)
    nextreport=t+30
    while time.monotonic()-t<seconds:
      if not s.solve():print('UNSAT family',dict(stats),'seconds',time.monotonic()-t,flush=True);return
      act={i-1 for i in s.get_model()if 1<=i<=len(A)};m=C.masks(act);ls,R=C.layers_set(m,1,stopset=G);stats['models']+=1
      if R&G:
        g=(ls[-1]&G).bit_length()-1;su=C.short_support(act,ls,g,rng);su,d=C.minimal(su,G,rng)
        if d>best:best=d;print('BEST',best,'actions',len(su),'models',stats['models'],'elapsed',time.monotonic()-t,flush=True)
        if d>=L:
          acts={A[i]for i in su};dd,gg,_=bfs(n,acts);v=min(ds for u,ds in dd.items()if G>>u&1);assert v==d
          print('VERIFIED PARTIAL',d,'full diameter',dd[gg],flush=True)
          with open(f'partial-cegis-{mask}-{bits}-{d}.txt','w')as f:print(' '.join(f'{p},{e}'for p,e in sorted(acts)),file=f)
          if n==7 and dd[gg]>=51:C.emit(su,gg,dd[gg],'answer-partial-cegis.txt')
          return
        add(s,[-(i+1)for i in su]);stats['short']+=1
      else:
        for S,rev in [(R,False),(C.layers_set(m,G,True)[1],True)]:add(s,C.cut(S,rev))
        stats['unreachable']+=1
      if time.monotonic()>=nextreport:
        print('checkpoint',dict(stats),'best',best,'learned',len(seen),'elapsed',time.monotonic()-t,flush=True);nextreport=time.monotonic()+30
 print('UNKNOWN experiment cap',dict(stats),'best',best,flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=7);p.add_argument('--mask',type=int,default=15);p.add_argument('--bits',type=int,default=3);p.add_argument('--L',type=int,default=45);p.add_argument('--seconds',type=int,default=1800);p.add_argument('--seed',type=int,default=1);x=p.parse_args();run(x.n,x.mask,x.bits,x.L,x.seconds,x.seed)
