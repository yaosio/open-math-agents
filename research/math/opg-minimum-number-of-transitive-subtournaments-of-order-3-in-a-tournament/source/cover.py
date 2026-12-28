#!/usr/bin/env python3
"""Finite SAT cover of 11-vertex tournaments using 5+6 factorization templates.
A failed template has >=3 cyclic cross triangles. All clauses are generated
from a self-contained description; no assumption of typical orientations.
"""
import argparse,ctypes,itertools,json,os,random,time
from pathlib import Path
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
N=11;E=list(itertools.combinations(range(N),2));T=list(itertools.combinations(range(N),3));idx={e:i for i,e in enumerate(E)}
LIB=Path(__file__).with_name('factor_templates.so')
l=ctypes.CDLL(str(LIB));l.prepare.argtypes=[ctypes.c_uint64,ctypes.c_uint64];l.find_templates.argtypes=[ctypes.c_uint64,ctypes.POINTER(ctypes.c_int),ctypes.c_int,ctypes.c_void_p];l.get_template.argtypes=[ctypes.c_int,ctypes.POINTER(ctypes.c_int)];NT=l.init_templates();assert NT==332640

def normalized(case):
    fixed={}
    if case in ('tt','cyc'):
        for g in [range(4),range(4,8),range(8,11)]:
            for i,j in itertools.combinations(g,2):fixed[i,j]=1
        if case=='cyc':fixed[8,10]=0
        # The two internally transitive fours are interchangeable.
        fixed[0,4]=1
    elif case=='no4':
        for g in [range(4),range(4,7),range(7,10)]:
            for i,j in itertools.combinations(g,2):fixed[i,j]=1
    elif case=='paley':
        fixed.update({e:1 for e in itertools.combinations(range(4),2)})
        fixed.update({(i,j):int((j-i)%7 in (1,2,4)) for i,j in itertools.combinations(range(4,11),2)})
    else:raise ValueError(case)
    return fixed

def base_clauses(fixed,case=None):
    for e,b in fixed.items():yield [idx[e]+1 if b else -idx[e]-1]
    if case=='no4':
        for quad in itertools.combinations(range(4,11),4):
            yield [56+T.index(t) for t in itertools.combinations(quad,3)]
    for k,(i,j,h) in enumerate(T):
        v=[idx[i,j]+1,idx[i,h]+1,idx[j,h]+1];c=56+k
        for bits in itertools.product((0,1),repeat=3):
            cyclic=bits[0]==bits[2] and bits[1]!=bits[0]
            yield [(-x if b else x) for x,b in zip(v,bits)]+[c if cyclic else -c]

def template(id):
    b=(ctypes.c_int*15)();l.get_template(id,b);return tuple(b)

def count_cyclic(t,m):return sum(m[56+j-1]>0 for j in t)

def clauses_for(t,top,encoding):
    z=[56+j for j in t]
    if encoding=='direct':return [[c for k,c in enumerate(z) if k not in pair] for pair in itertools.combinations(range(15),2)],top
    enc=CardEnc.atleast(z,bound=3,top_id=top,encoding=EncType.seqcounter)
    return enc.clauses,enc.nv

def run(case,solver,batch,budget,encoding,out):
    fixed=normalized(case);mask=sum(1<<idx[e] for e in fixed);val=sum(b<<idx[e] for e,b in fixed.items());l.prepare(mask,val)
    used=(ctypes.c_uint8*NT)();buf=(ctypes.c_int*batch)();start=time.monotonic();rounds=0;ids=[];top=220
    with Solver(name=solver,bootstrap_with=list(base_clauses(fixed,case))) as s:
        while True:
            if time.monotonic()-start>budget:break
            sat=s.solve()
            if not sat:
                print('UNSAT',case,'templates',len(ids),'rounds',rounds,'seconds',time.monotonic()-start,'stats',s.accum_stats(),flush=True);status='UNSAT';break
            m=s.get_model();v=sum((m[i]>0)<<i for i in range(55));assert v&mask==val
            q=l.find_templates(v,buf,batch,used)
            if q==0:
                print('RESTRICTED COUNTEREXAMPLE',case,v,flush=True);status='miss';Path(out+'.miss').write_text(str(v)+'\n');break
            for id in list(buf)[:q]:
                used[id]=1;ids.append(id);t=template(id);assert count_cyclic(t,m)<=2
                if encoding=='native':s.add_atmost([-56-j for j in t],12)
                else:
                    c,top=clauses_for(t,top,encoding);s.append_formula(c)
            rounds+=1
            if rounds%40==0:
                print(case,'round',rounds,'templates',len(ids),'time',round(time.monotonic()-start,2),'stats',s.accum_stats(),flush=True)
                Path(out).write_text(json.dumps({'case':case,'status':'partial','templates':ids}))
        else:status='timeout'
    if 'status' not in locals():status='timeout'
    Path(out).write_text(json.dumps({'case':case,'status':status,'templates':ids}));print('FINAL',case,status,len(ids),time.monotonic()-start,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('case',choices=['tt','cyc','paley','no4']);p.add_argument('--solver',default='minicard');p.add_argument('--batch',type=int,default=4);p.add_argument('--budget',type=float,default=160);p.add_argument('--encoding',choices=['native','seq','direct'],default='native');p.add_argument('--out',required=True);a=p.parse_args();run(a.case,a.solver,a.batch,a.budget,a.encoding,a.out)
