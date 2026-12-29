"""Search fixed K6 terminal gadget: every +z port can extend vertically to infinity,
and all terminal x distinct. A gadget suffices to draw disjoint K6 blocks joined
by arbitrary matching edges, with K7-e terminals handled separately."""
from lazy_full_sat import FullSAT,neg
from itertools import combinations
from sweep_verify import sweep_verify
from free_bend_order import Edge,verify
import time,json

class Terminal(FullSAT):
    def ray_sign(self,v):return -1 if getattr(self,"balanced",False) and v>=3 else 1
    def ray_conflict(self,p,R,sign):
        for h,(a,b) in enumerate(R):
            I=[i for i in range(3) if a[i]!=b[i]][0]
            if I==2:
                if p[:2]==a[:2] and (max(a[2],b[2])>p[2] if sign==1 else min(a[2],b[2])<p[2]):yield h
            elif sign*(a[2]-p[2])>0:
                k=1-I
                if p[k]==a[k] and min(a[I],b[I])<=p[I]<=max(a[I],b[I]):yield h
    def ray_refine(self,pos,shapes,rs):
        added=0
        for v,p in enumerate(pos):
            P=self.vertex[v]
            for e,r in enumerate(rs):
                s=shapes[e]
                for h in self.ray_conflict(p,r,self.ray_sign(v)):
                    a,b,i=self.route[e,s][h]
                    if i==2:
                        cond=[neg(self.eq(P[k],a[k])) for k in (0,1)]
                        cond.append(self.land(neg(self.lt(P[2],a[2])),neg(self.lt(P[2],b[2]))) if self.ray_sign(v)==1 else self.land(neg(self.lt(a[2],P[2])),neg(self.lt(b[2],P[2]))))
                    else:
                        cond=[neg(self.eq(P[1-i],a[1-i])),(neg(self.lt(P[2],a[2])) if self.ray_sign(v)==1 else neg(self.lt(a[2],P[2]))),self.outside(a[i],b[i],P[i])]
                    self.add([neg(self.choices[e,s]),*cond]);added+=1
        return added
    def solve_terminal(self,rounds,ms):
        from pysat.solvers import Solver
        start=time.monotonic()
        with Solver(name='cadical153',bootstrap_with=self.clauses) as sat:
            self.sat=sat
            for j in range(rounds):
                if (time.monotonic()-start)*1000>ms:return 'UNKNOWN',None
                if not sat.solve():return 'UNSAT',None
                pos,shapes,rs=self.decode(set(sat.get_model()))
                n=self.refine_ties(pos,shapes) if self.canonical else 0
                nr=self.ray_refine(pos,shapes,rs)
                self.stats['ray_refinements']+=nr;self.stats['tie_cuts']+=n;self.stats['rounds']=j+1
                e=[Edge(u,v,s) for (u,v),s in zip(self.es,shapes)]
                if sweep_verify(pos,e,rs):
                    if n or nr:continue
                    assert verify(pos,e,rs)
                    return 'SAT',(pos,e,rs)
                nr=self.refine(pos,shapes,rs);assert nr
                self.stats['refinements']+=nr
            return 'UNKNOWN',None

if __name__=='__main__':
 import argparse
 ap=argparse.ArgumentParser();ap.add_argument('--balanced',action='store_true');ap.add_argument('--ms',type=int,default=20000);a=ap.parse_args()
 es=list(combinations(range(6),2));S=Terminal(6,es,canonical=True,compact=True,symmetry=False);S.balanced=a.balanced
 for e,(u,v) in enumerate(es):
  for x in (u,v):S.add([neg(S.portvar[e,x,2,S.ray_sign(x)])])
 for u,v in es:S.add([neg(S.eq(S.vertex[u][0],S.vertex[v][0]))])
 t=time.monotonic();ans,d=S.solve_terminal(3000,a.ms);print(ans,dict(S.stats),time.monotonic()-t,flush=True)
 if d:
  pos,edges,R=d;data={'pos':pos,'routes':R};print(json.dumps(data));open('/tmp/k6-balanced-rays.json' if a.balanced else '/tmp/k6-upward-rays.json','w').write(json.dumps(data))
