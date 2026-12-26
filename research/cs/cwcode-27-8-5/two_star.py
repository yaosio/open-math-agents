"""Exact sixteen two-normal-star cases for K5 packing on 27 points.
Usage: python two_star.py [--case NAME --pilot SECONDS] [--export DIR]
No external submissions; solver pilot is scipy/HiGHS, not an exact negative certificate.
"""
from itertools import combinations
from collections import Counter
from dataclasses import dataclass
import json, pathlib, argparse, time, math

CASES = []
for parts in [(6,), (4,2), (3,3), (2,2,2)]:
    CASES.append(("same-"+''.join(map(str,parts)), "same", parts))
for paths, extra in [((1,3,3),(3,)),((1,3,5),(2,)),((3,3,3),(2,)),
                     ((1,3,9),()),((1,5,7),()),((3,3,7),()),((3,5,5),())]:
    CASES.append(("theta-"+'-'.join(map(str,paths))+('+'+''.join(map(str,extra)) if extra else ''),
                  "theta", (paths,extra)))
for cyc1,cyc2,link,extra in [(4,4,1,(2,)),(4,8,1,()),(6,6,1,()),(4,6,3,()),(4,4,5,())]:
    CASES.append((f"dumbbell-{cyc1}-{cyc2}-{link}"+('+'+''.join(map(str,extra)) if extra else ''),
                  "dumbbell",(cyc1,cyc2,link,extra)))
assert len(CASES)==16

class Builder:
    def __init__(self):
        self.n=[0,0]
        self.edges=set()
    def new(self,s):
        i=self.n[s];self.n[s]+=1;return (s,i)
    def edge(self,u,v):
        assert u[0]!=v[0]
        if u[0]:u,v=v,u
        assert (u[1],v[1]) not in self.edges
        self.edges.add((u[1],v[1]))
    def path(self,u,v,L):
        assert (u[0]^v[0])==L%2
        t=u
        for _ in range(L-1):
            p=self.new(1-t[0]); self.edge(t,p);t=p
        self.edge(t,v)
    def cycle(self,L,u=None):
        assert L>=4 and L%2==0
        if u is None:u=self.new(0)
        self.path(u,u,L)

@dataclass
class Case:
    name: str
    matrix: list
    complement: list
    fixed: list
    labels: list   # index=physical point id 0..26; value (row,col) or special star marker
    candidates: list
    pairlist: list
    caps: list

def generate(spec):
    name,kind,info=spec
    b=Builder(); defective=None
    if kind=="same":
        extra=info
    elif kind=="theta":
        paths,extra=info;u=b.new(0);v=b.new(1);defective=(u[1],v[1])
        for L in paths:b.path(u,v,L)
    else:
        c1,c2,link,extra=info;u=b.new(0);v=b.new(1);defective=(u[1],v[1])
        b.cycle(c1,u);b.cycle(c2,v);b.path(u,v,link)
    for m in extra:b.cycle(2*m)
    assert b.n==[6,6],(name,b.n)
    M=[(i,j) for i in range(6) for j in range(6) if (i,j) not in b.edges]
    rows=Counter(i for i,j in M);cols=Counter(j for i,j in M)
    assert len(M)==(24 if kind=="same" else 23)
    if defective is None:
        assert set(rows.values())==set(cols.values())=={4}
    else:
        assert [i for i in range(6) if rows[i]==3]==[defective[0]]
        assert [j for j in range(6) if cols[j]==3]==[defective[1]]
    labels=[(-1,-1),(-1,-1)]+M
    if defective is None:
        labels.append((6,6)) # isolated common unused point
    else:
        i,j=defective
        labels.extend([(6,j),(i,6)]) # u absent from x star; v absent from y star
    assert len(labels)==27
    R=[[p for p in range(2,27) if labels[p][0]==i]for i in range(6)]
    C=[[p for p in range(2,27) if labels[p][1]==j]for j in range(6)]
    assert all(len(L)==4 for L in R+C)
    fixed=[tuple([0]+L) for L in R]+[tuple([1]+L) for L in C]
    assert check_pack(fixed)
    caps=[6-sum(p in L for L in fixed) for p in range(2,27)]
    assert sum(caps)==102
    # Independent full-combination count by row/col transversality.
    cand=[tuple(L) for L in combinations(range(2,27),5)
          if len({labels[p][0] for p in L})==len({labels[p][1] for p in L})==5]
    # Independent direct matching enumeration by row-group DFS.
    groups=[[p for p in range(2,27) if labels[p][0]==i]for i in range(7)]
    direct=[]
    def walk(i,used,L):
        if len(L)==5:
            direct.append(tuple(sorted(L)));return
        if i==7 or len(L)+(7-i)<5:return
        walk(i+1,used,L)
        for p in groups[i]:
            j=labels[p][1]
            if not (used>>j&1):walk(i+1,used|(1<<j),L+[p])
    walk(0,0,[])
    assert sorted(cand)==sorted(direct)
    # Independently check every resulting block does not meet any fixed block twice.
    assert all(all(len(set(L)&set(B))<=1 for B in fixed)for L in cand)
    pairlist=[(p,q)for p,q in combinations(range(2,27),2)
              if labels[p][0]!=labels[q][0] and labels[p][1]!=labels[q][1]]
    assert len(pairlist)==228
    return Case(name,M,sorted(b.edges),fixed,labels,cand,pairlist,caps)

def check_pack(blocks):
    return all(len(B)==5 and len(set(B))==5 and all(0<=p<27 for p in B)for B in blocks) and \
           all(len(set(B)&set(C))<=1 for B,C in combinations(blocks,2))

def solve(case,seconds):
    from scipy.optimize import milp, Bounds, LinearConstraint
    from scipy.sparse import coo_array
    import numpy as np
    n=len(case.candidates)
    idx={P:i+1 for i,P in enumerate(case.pairlist)}
    K=1+len(idx)
    rows=[];cols=[]
    for j,B in enumerate(case.candidates):
        rows.append(0);cols.append(j)
        for P in combinations(B,2):rows.append(idx[P]);cols.append(j)
        for p in B:rows.append(K+p-2);cols.append(j)
    A=coo_array((np.ones(len(rows)),(np.array(rows,dtype=np.int32),np.array(cols,dtype=np.int32))),
                shape=(K+25,n)).tocsc()
    point_lo=np.array([cap if 6 in case.labels[p] else cap-2 for p,cap in zip(range(2,27),case.caps)])
    lo=np.r_[20,np.zeros(len(idx)),point_lo]
    hi=np.r_[20,np.ones(len(idx)),case.caps]
    # zero objective, exact feasibility target; status 2 is NOT independently verified here.
    t=time.monotonic()
    r=milp(np.zeros(n),integrality=np.ones(n,dtype=np.uint8),
           bounds=Bounds(np.zeros(n),np.ones(n)),constraints=LinearConstraint(A,lo,hi),
           options={"time_limit":seconds,"disp":False})
    print(case.name,"pilot",r.status,r.message,"seconds",round(time.monotonic()-t,3),
          "nodes",getattr(r,"mip_node_count",None),flush=True)
    if r.x is not None:
        B=case.fixed+[L for j,L in enumerate(case.candidates) if r.x[j]>.5]
        if len(B)==32 and check_pack(B):
            p=pathlib.Path(__file__).with_name("candidate_"+case.name+".json")
            p.write_text(json.dumps(B));print("VERIFIED WITNESS",p,flush=True)
        else: print("invalid/nonwitness incumbent",len(B),flush=True)

def export(case,dir):
    p=pathlib.Path(dir);p.mkdir(parents=True,exist_ok=True)
    (p/(case.name+".json")).write_text(json.dumps(case.__dict__))

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--case");p.add_argument("--pilot",type=float)
    p.add_argument("--export");a=p.parse_args()
    for spec in CASES:
        if a.case and a.case!=spec[0]:continue
        t=time.monotonic();c=generate(spec)
        print(c.name,len(c.matrix),len(c.candidates),"pairs",len(c.pairlist),
              "candidate incidence minmax",min(sum(p in B for B in c.candidates)for p in range(2,27)),
              max(sum(p in B for B in c.candidates)for p in range(2,27)),
              "build s",round(time.monotonic()-t,3),flush=True)
        if a.export:export(c,a.export)
        if a.pilot:solve(c,a.pilot)
