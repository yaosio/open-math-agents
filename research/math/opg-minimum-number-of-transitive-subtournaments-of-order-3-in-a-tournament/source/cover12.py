"""CEGIS certificate: use four disjoint matchings across 4+8, one TT3 on B,
and guaranteed at least one inside S=4. Need 17 predetermined transitive triples.
"""
import argparse,ctypes,itertools,json,random,time
from pathlib import Path
from pysat.solvers import Solver
N=12;E=list(itertools.combinations(range(N),2));T=list(itertools.combinations(range(N),3));idx={e:i for i,e in enumerate(E)};M=(1<<64)-1
l=ctypes.CDLL(str(Path(__file__).with_name('match12.so')));l.find_matching.argtypes=[ctypes.c_uint64,ctypes.c_uint64,ctypes.POINTER(ctypes.c_int),ctypes.c_int,ctypes.c_uint64];l.init_matching()
def normalized(case):
 f={e:1 for g in [range(4),range(4,8)] for e in itertools.combinations(g,2)}
 f[0,4]=1
 if case in ('ttt','ttc'):
  f.update({e:1 for e in itertools.combinations(range(8,12),2)})
  f[0,8]=int(case=='ttt');f[4,8]=1
 elif case in ('source','mixed'):
  f.update({(8,9):1,(9,10):1,(8,10):0,(8,11):0,(9,11):int(case=='mixed'),(10,11):int(case=='mixed')})
 else:raise ValueError(case)
 return f

def base(fixed):
 for e,b in fixed.items(): yield [idx[e]+1 if b else -idx[e]-1]
 for k,(i,j,h) in enumerate(T):
  vv=[idx[i,j]+1,idx[i,h]+1,idx[j,h]+1];c=67+k
  for bits in itertools.product((0,1),repeat=3):
   cyc=bits[0]==bits[2] and bits[1]!=bits[0]
   yield [(-v if b else v) for v,b in zip(vv,bits)]+[c if cyc else -c]

def run(case,batch,budget,out,solver):
 f=normalized(case);mask=sum(1<<idx[e] for e in f);val=sum(b<<idx[e] for e,b in f.items());r=random.Random(631);b=(ctypes.c_int*(17*batch))();start=time.monotonic();rounds=0;templates=[];seen=set();status='timeout'
 with Solver(name=solver,bootstrap_with=list(base(f))) as s:
  while time.monotonic()-start<budget:
   if not s.solve():status='UNSAT';break
   m=s.get_model();v=sum((m[i]>0)<<i for i in range(66));assert v&mask==val
   count=l.find_matching(v&M,v>>64,b,batch,r.getrandbits(64))
   if not count:
    print('RESTRICTED MISS',case,v,flush=True);status='miss';Path(out+'.miss').write_text(str(v)+'\n');break
   for j in range(count):
    t=tuple(sorted(b[17*j:17*(j+1)]));assert len(set(t))==17 and all(m[66+k]<0 for k in t) and t not in seen
    seen.add(t);templates.append(t);s.add_clause([67+k for k in t])
   rounds+=1
   if rounds%100==0:
    print(case,rounds,len(templates),round(time.monotonic()-start,2),s.accum_stats(),flush=True)
    Path(out).write_text(json.dumps({'case':case,'status':'partial','templates':templates},separators=(',',':')))
  print('FINAL',case,status,rounds,len(templates),time.monotonic()-start,s.accum_stats(),flush=True)
 Path(out).write_text(json.dumps({'case':case,'status':status,'templates':templates},separators=(',',':')))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('case',choices=['ttt','ttc','source','mixed']);p.add_argument('--batch',type=int,default=16);p.add_argument('--budget',type=int,default=180);p.add_argument('--out',required=True);p.add_argument('--solver',default='cadical195');a=p.parse_args();run(a.case,a.batch,a.budget,a.out,a.solver)
