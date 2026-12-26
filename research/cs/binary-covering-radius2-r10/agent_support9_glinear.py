#!/usr/bin/env python3
"""Exact SAT after normalization of G-linear tagged four-tile skeleton."""
from itertools import combinations
from agent_sixfibers import mul
import json,time,ctypes,pathlib,sys,re,collections
def fixed():
 P=[]
 for i,m in enumerate([0,1,2]):
  for tag in range(2):
   q=2*i+tag
   for h in range(4):
    y=mul(m,h^(4 if tag else 0));P.append((q<<6)|h|(y<<2))
 for y in range(8):P.append((6<<6)|32|(y<<2))
 assert len(P)==32
 return P
def encode(e,f):
 P=fixed();old={a^b for a,b in combinations(P,2)}
 assert all((q<<6)|v in old for q in range(2,8) for v in range(64))
 l=['(set-logic QF_FD)','(set-option :produce-models true)','(set-option :timeout 180000)']
 for name,n in [('e',e),('f',f)]:
  l += [f'(declare-fun {name}{i} () Bool)' for i in range(64)]
  l += [f'(assert ((_ pbeq {n} '+' '.join(['1']*64)+') '+' '.join(name+str(i) for i in range(64))+'))']
 l += ['(assert e0)']
 for d in range(1,1024):
  if d in old:continue
  q=d>>6;r=d&63
  if q==0:
   opts=[f'(and {v}{i} {v}{i^r})' for v in ['e','f'] for i in range(64) if i<(i^r)]
  elif q==1:
   opts=[f'(and e{i} f{i^r})' for i in range(64)]
  else:
   opts=[]
   for a in P:
    b=a^d;bq=b>>6
    if bq in [8,9]:opts.append(('e' if bq==8 else 'f')+str(b&63))
  assert opts,(q,r)
  l.append('(assert (or '+' '.join(opts)+'))')
 l+=['(check-sat)']
 return '\n'.join(l)
if __name__=='__main__':
 e,f=map(int,sys.argv[1:]) if len(sys.argv)>1 else (9,9)
 t=time.time();st=encode(e,f);p=f'radius2/agent-support9-glinear-{e}-{f}.smt2';pathlib.Path(p).write_text(st)
 print('fixed',fixed(),'bytes',len(st),flush=True)
 lib=ctypes.CDLL('libz3.so.4');lib.Z3_mk_config.restype=ctypes.c_void_p;lib.Z3_mk_context.argtypes=[ctypes.c_void_p];lib.Z3_mk_context.restype=ctypes.c_void_p
 lib.Z3_eval_smtlib2_string.argtypes=[ctypes.c_void_p,ctypes.c_char_p];lib.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
 c=lib.Z3_mk_context(lib.Z3_mk_config());out=lib.Z3_eval_smtlib2_string(c,st.encode()).decode();print(out,'secs',time.time()-t,flush=True)
 if out.startswith('sat'):
  out=lib.Z3_eval_smtlib2_string(c,('(get-value ('+' '.join(v+str(i) for v in ['e','f'] for i in range(64))+'))').encode()).decode();print(out,flush=True)
  E=sorted(int(i) for i in re.findall(r'\(e(\d+) true\)',out)); F=sorted(int(i) for i in re.findall(r'\(f(\d+) true\)',out))
  S=fixed()+[(8<<6)|i for i in E]+[(9<<6)|i for i in F]
  assert len(S)==len(set(S))==50 and len({a^b for a,b in combinations(S,2)})==1023
  json.dump({'columns':[s for s in S if s]},open('radius2/agent-support9-glinear-solution.json','w'));print('SOLUTION',flush=True)
