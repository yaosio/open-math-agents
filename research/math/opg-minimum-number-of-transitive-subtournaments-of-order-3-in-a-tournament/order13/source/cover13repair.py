"""Normalize an actual failed one-cycle Latin extension, then repack locally."""
import argparse,ctypes,json,time,itertools,random
from pathlib import Path
from pysat.solvers import Solver
C=itertools.combinations;M=(1<<64)-1
E=list(C(range(13),2));T=list(C(range(13),3));EI={e:i+1 for i,e in enumerate(E)};TI={t:i+79 for i,t in enumerate(T)}
l=ctypes.CDLL(str(Path(__file__).with_name('repair13.so')));l.init_repair();l.find_repair.argtypes=[ctypes.c_uint64,ctypes.c_uint64,ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),ctypes.c_int,ctypes.c_uint64]
def base(case):
 f={(0,4):1,(4,8):1,(0,8):0}
 for e,b in f.items():yield [EI[e] if b else -EI[e]]
 for a,b,d in T:
  v=[EI[a,b],EI[a,d],EI[b,d]]
  for bits in itertools.product((0,1),repeat=3):
   cyc=bits[0]==bits[2] and bits[1]!=bits[0]
   yield [(-i if k else i) for i,k in zip(v,bits)]+[TI[a,b,d] if cyc else -TI[a,b,d]]
 for i in range(4):
  for j in range(4):
   if i or j:yield [-TI[i,4+j,8+(i^j if case=='xor' else (i+j)%4)]]
 # The initially attempted extension can fail only if some spoke cannot
 # be avoided. Relabel that endpoint to 0, added vertex x=12.
 ts=[t for t in C((0,1,2,3,12),3) if not {0,12}<=set(t)]
 pairs=[(a,b) for a,b in C(ts,2) if len(set(a)&set(b))==1];assert len(pairs)==6
 for a,b in pairs:yield [TI[a],TI[b]]
def run(case,batch,budget,out):
 r=random.Random(1343);b=(ctypes.c_int*(22*batch))();start=time.monotonic();rounds=0;templates=[];seen=set();status='timeout';hist=[0]*4
 def save(st):Path(out).write_text(json.dumps({'case':case,'status':st,'templates':templates,'repair_hist':hist},separators=(',',':')))
 with Solver(name='cadical195',bootstrap_with=list(base(case))) as s:
  while time.monotonic()-start<budget:
   if not s.solve():status='UNSAT';break
   m=s.get_model();v=sum((m[i]>0)<<i for i in range(78))
   for rr in (1,2,3):
    n=l.find_repair(v&M,v>>64,int(case=='plus'),rr,b,batch,r.getrandbits(64))
    if n>0:hist[rr]+=1;break
    assert n>=0
   if not n:
    print('RESTRICTED MISS',case,v,flush=True);status='miss';Path(out+'.miss').write_text(str(v)+'\n');break
   add=0
   for j in range(n):
    p=tuple(sorted(b[22*j:22*(j+1)]));assert len(set(p))==22 and all(m[78+k]<0 for k in p)
    edges=[e for k in p for e in C(T[k],2)];assert len(set(edges))==66
    if p in seen:continue
    seen.add(p);templates.append(p);s.add_clause([79+k for k in p]);add+=1
   assert add
   rounds+=1
   if rounds%20==0:
    print(case,rounds,len(templates),round(time.monotonic()-start,2),hist,s.accum_stats(),flush=True);save('partial')
  print('FINAL',case,status,rounds,len(templates),time.monotonic()-start,hist,s.accum_stats(),flush=True);save(status)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('case',choices=['xor','plus']);p.add_argument('--batch',type=int,default=8);p.add_argument('--budget',type=int,default=180);p.add_argument('--out',required=True);a=p.parse_args();run(a.case,a.batch,a.budget,a.out)
