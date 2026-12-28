"""Bounded local repair CEGIS for n14 from prior n12 Latin theorem."""
import argparse,ctypes,json,time,itertools,random
from pathlib import Path
from pysat.solvers import Solver
C=itertools.combinations;M=(1<<64)-1
E=list(C(range(14),2));T=list(C(range(14),3));EI={e:i+1 for i,e in enumerate(E)};TI={t:i+92 for i,t in enumerate(T)}
l=ctypes.CDLL(str(Path(__file__).with_name('repair14.so')));l.init_repair();l.find_repair.argtypes=[ctypes.c_uint64,ctypes.c_uint64,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),ctypes.c_int,ctypes.c_uint64]
def base(case,ncyc,branch):
 f={(12,13):1}
 if ncyc:f.update({(0,4):1,(4,8):1,(0,8):0})
 for e,b in f.items():yield [EI[e] if b else -EI[e]]
 for a,b,d in T:
  v=[EI[a,b],EI[a,d],EI[b,d]]
  for bits in itertools.product((0,1),repeat=3):
   cyc=bits[0]==bits[2] and bits[1]!=bits[0]
   yield [(-i if k else i) for i,k in zip(v,bits)]+[TI[a,b,d] if cyc else -TI[a,b,d]]
 for i in range(4):
  for j in range(4):
   if not ncyc or i or j:yield [-TI[i,4+j,8+(i^j if case=='xor' else (i+j)%4)]]
 # Obstructions to packing only in three K6 blocks sharing xy.
 def forbid(g,k,avoid):
  V=tuple(range(4*g,4*g+4))+(12,13)
  tt=[t for t in C(V,3) if not avoid or not {12,13}<=set(t)]
  for ts in C(tt,k):
   es=[e for t in ts for e in C(t,2)]
   if len(set(es))==3*k:yield [TI[t] for t in ts]
 if branch=='d':yield from forbid(0,3,True)
 elif branch=='ccc':
  for g in range(3):yield from forbid(g,4,False)
 elif branch=='noa':
  for g in range(3):yield from forbid(g,4,True)
 elif branch=='onea':
  for g in (1,2):yield from forbid(g,4,False)
 else:raise ValueError(branch)
def run(case,ncyc,branch,batch,budget,out):
 r=random.Random(1443);b=(ctypes.c_int*(26*batch))();start=time.monotonic();rounds=0;templates=[];seen=set();status='timeout';hist=[0]*5
 prior={TI[i,4+j,8+(i^j if case=='xor' else (i+j)%4)]-92 for i in range(4) for j in range(4) if not ncyc or i or j}
 packvars={};capvars={};newvar=455;sigs=set()
 def fresh():
  nonlocal newvar
  newvar+=1;return newvar
 def pv(s,pack):
  pack=tuple(pack)
  if pack in packvars:return packvars[pack]
  v=fresh();packvars[pack]=v
  for j in pack:s.add_clause([-v,-j])
  s.add_clause([v,*pack]);return v
 def cap(s,g,k,forbid):
  if not k:return None
  key=(g,k,tuple(sorted(forbid)))
  if key in capvars:return capvars[key]
  V=tuple(range(4*g,4*g+4))+(12,13)
  tt=[t for t in C(V,3) if not set(C(t,2))&forbid]
  choices=[]
  for pack in C(tt,k):
   if all(len(set(a)&set(b))<=1 for a,b in C(pack,2)):
    choices.append(pv(s,tuple(TI[t] for t in pack)))
  assert choices
  v=fresh();capvars[key]=v
  for w in choices:s.add_clause([-w,v])
  s.add_clause([-v,*choices]);return v
 def generalized(s,p):
  cross=[];local=[[],[],[]];usedxy=-1
  for i in p:
   t=T[i];groups={j//4 for j in t if j<12}
   if len(groups)>1:
    if i not in prior:cross.append(i)
   else:
    g=next(iter(groups));local[g].append(i)
    if {12,13}<=set(t):assert usedxy==-1;usedxy=g
  newused={e for i in cross for e in C(T[i],2)}
  ks=tuple(map(len,local));key=(tuple(cross),ks,usedxy)
  if key in sigs:return False
  sigs.add(key);cl=[92+i for i in cross]
  for g,k in enumerate(ks):
   V=set(range(4*g,4*g+4))|{12,13}
   forb={e for e in newused if set(e)<=V}
   if g!=usedxy:forb.add((12,13))
   v=cap(s,g,k,forb)
   if v:cl.append(-v)
  s.add_clause(cl);templates.append(p);return True
 def save(st):Path(out).write_text(json.dumps({'case':case,'ncyc':ncyc,'branch':branch,'status':st,'templates':templates,'repair_hist':hist},separators=(',',':')))
 with Solver(name='cadical195',bootstrap_with=list(base(case,ncyc,branch))) as s:
  while time.monotonic()-start<budget:
   if not s.solve():status='UNSAT';break
   m=s.get_model();v=sum((m[i]>0)<<i for i in range(91))
   for rr in (1,2,3):
    n=l.find_repair(v&M,v>>64,int(case=='plus'),ncyc,rr,b,batch,r.getrandbits(64))
    if n>0:hist[rr]+=1;break
    assert n>=0
   if not n:
    print('RESTRICTED MISS',case,ncyc,v,flush=True);status='miss';Path(out+'.miss').write_text(str(v)+'\n');break
   add=0
   for j in range(n):
    p=tuple(sorted(b[26*j:26*(j+1)]));assert len(set(p))==26 and all(m[91+k]<0 for k in p)
    edges=[e for k in p for e in C(T[k],2)];assert len(set(edges))==78
    if p in seen:continue
    seen.add(p);add+=generalized(s,p)
   assert add
   rounds+=1
   if rounds%100==0:
    print(case,ncyc,rounds,len(templates),newvar,round(time.monotonic()-start,2),hist,s.accum_stats(),flush=True);save('partial')
  print('FINAL',case,ncyc,status,rounds,len(templates),time.monotonic()-start,hist,s.accum_stats(),flush=True);save(status)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('case',choices=['xor','plus']);p.add_argument('ncyc',type=int,choices=[0,1]);p.add_argument('branch',choices=['d','ccc','noa','onea']);p.add_argument('--batch',type=int,default=12);p.add_argument('--budget',type=int,default=150);p.add_argument('--out',required=True);a=p.parse_args();run(a.case,a.ncyc,a.branch,a.batch,a.budget,a.out)
