"""CEGIS on three four-vertex groups and a Latin-square transversal design.
All sixteen cross triangles use disjoint arcs; at most one cyclic leaves 15
transitive cross triangles and three guaranteed internal transitive triples."""
import argparse,ctypes,json,time
from pathlib import Path
import itertools
from pysat.solvers import Solver
import cover12 as c
l=ctypes.CDLL(str(Path(__file__).with_name('latin12div.so')));l.prepare_latin.argtypes=[ctypes.c_uint64]*4;l.find_latin.argtypes=[ctypes.c_uint64,ctypes.c_uint64,ctypes.POINTER(ctypes.c_int),ctypes.c_int,ctypes.c_void_p];l.get_latin.argtypes=[ctypes.c_int,ctypes.POINTER(ctypes.c_int)];NT=l.init_latin();assert NT==3326400

def run(case,batch,budget,out):
 f=c.normalized(case);mask=sum(1<<c.idx[e] for e in f);val=sum(b<<c.idx[e] for e,b in f.items());l.prepare_latin(mask&c.M,mask>>64,val&c.M,val>>64);used=(ctypes.c_uint8*NT)();b=(ctypes.c_int*batch)();t=(ctypes.c_int*16)();start=time.monotonic();rounds=0;templates=[];status='timeout'
 # Reuse all previously found Latin templates and one-triple-reserve witnesses.
 ti={t:i for i,t in enumerate(c.T)}
 parts=[]
 for a in itertools.combinations(range(1,12),3):
  a=(0,)+a;remaining=sorted(set(range(12))-set(a))
  for b0 in itertools.combinations(remaining[1:],3):
   b0=(remaining[0],)+b0;c0=sorted(set(remaining)-set(b0))
   parts.append([67+ti[t] for g in (a,b0,c0) for t in itertools.combinations(g,3)])
 assert len(parts)==5775
 with Solver(name='minicard',bootstrap_with=list(c.base(f))+parts) as s:
  known=set();mknown=set()
  for p in [Path('tt3/results')/f'12-latin-{case}.json',Path('tt3/results')/f'12-{case}.json']:
   try:j=json.load(open(p))
   except:continue
   for tt in j.get('templates',[]):
    k=tuple(sorted(tt))
    if len(k)==16:known.add(k)
    elif len(k)==17:mknown.add(k)
  for t0 in known:s.add_atmost([-67-i for i in t0],14)
  for t0 in mknown:s.add_clause([67+i for i in t0])
  print('initial bank',len(known),len(mknown),flush=True)
  while time.monotonic()-start<budget:
   if not s.solve():status='UNSAT';break
   m=s.get_model();v=sum((m[i]>0)<<i for i in range(66));assert v&mask==val
   count=l.find_latin(v&c.M,v>>64,b,batch,used)
   if not count:print('RESTRICTED MISS',case,v,flush=True);status='miss';Path(out+'.miss').write_text(str(v)+'\n');break
   for id in list(b)[:count]:
    used[id]=1;l.get_latin(id,t);p=tuple(t);assert len(set(p))==16 and sum(m[66+k]>0 for k in p)<=1
    templates.append(p);s.add_atmost([-67-k for k in p],14)
   rounds+=1
   if rounds%50==0:
    print(case,rounds,len(templates),round(time.monotonic()-start,2),s.accum_stats(),flush=True);Path(out).write_text(json.dumps({'case':case,'status':'partial','templates':templates},separators=(',',':')))
  print('FINAL',case,status,rounds,len(templates),time.monotonic()-start,s.accum_stats(),flush=True)
 Path(out).write_text(json.dumps({'case':case,'status':status,'templates':templates,'initial_latin':[list(x) for x in known],'initial_match':[list(x) for x in mknown]},separators=(',',':')))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('case',choices=['ttt','ttc','source','mixed']);p.add_argument('--batch',type=int,default=8);p.add_argument('--budget',type=int,default=200);p.add_argument('--out',required=True);a=p.parse_args();run(a.case,a.batch,a.budget,a.out)
