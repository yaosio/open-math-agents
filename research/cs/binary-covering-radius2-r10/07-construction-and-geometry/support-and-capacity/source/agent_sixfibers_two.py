#!/usr/bin/env python3
import itertools,sys,ctypes,time,re,json,pathlib
from agent_sixfibers import mul,L,lineclasses,Q
# Two nonlinear fibers. Four chosen linear directions; complement all others.
selected=[None,0,1,2]
omitted=[3,4,5,6,7]
def encode(na,nb):
 l=['(set-logic QF_FD)','(set-option :produce-models true)','(set-option :timeout 180000)']
 for v,n in [('a',na),('b',nb)]:
  l += [f'(declare-fun {v}{i} () Bool)' for i in range(64)]
  l += [f'(assert ((_ pbeq {n} '+' '.join(['1']*64)+') '+' '.join(v+str(i) for i in range(64))+'))']
  l += [f'(assert {v}0)'] # independent translations of each fiber preserve fullness
  for s in selected:
   for line in lineclasses(s):l.append('(assert (or '+' '.join(v+str(i) for i in sorted(line))+'))')
 # one fixed difference must occur somewhere; if equal sizes swap fibers to enforce a.
 d=25
 if na==nb:l.append(f'(assert a{d})')
 else:l.append(f'(assert (or a{d} b{d}))')
 for d in range(64):
  l.append('(assert (or '+' '.join(f'(and a{i} b{i^d})' for i in range(64))+'))')
 for s in omitted:
  for d in L(s)[1:]:
   l.append('(assert (or '+' '.join(f'(and {v}{i} {v}{i^d})' for v in ['a','b'] for i in range(64) if i<(i^d))+'))')
 return '\n'.join(l+['(check-sat)'])
def check(A,B):
 assert len(A)+len(B)==18
 S=[(q<<6)|t for q,s in zip(Q[:4],selected) for t in L(s)]+[(Q[4]<<6)|t for t in A]+[(Q[5]<<6)|t for t in B]
 assert len(S)==len(set(S))==50 and 0 in S
 assert len({a^b for a,b in itertools.combinations(S,2)})==1023
 print('SOLUTION',Q,A,B,S,flush=True)
 json.dump({'columns':[s for s in S if s]},open('radius2/agent-sixfibers-two-solution.json','w'))
if __name__=='__main__':
 na,nb=map(int,sys.argv[1:]) if len(sys.argv)>1 else (9,9)
 st=encode(na,nb);pathlib.Path(f'radius2/agent-sixfibers-two-{na}-{nb}.smt2').write_text(st)
 lib=ctypes.CDLL('libz3.so.4')
 lib.Z3_mk_config.restype=ctypes.c_void_p
 lib.Z3_mk_context.argtypes=[ctypes.c_void_p];lib.Z3_mk_context.restype=ctypes.c_void_p
 lib.Z3_eval_smtlib2_string.argtypes=[ctypes.c_void_p,ctypes.c_char_p];lib.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
 t=time.time();c=lib.Z3_mk_context(lib.Z3_mk_config());print('quotient',Q,'SMT bytes',len(st),flush=True)
 out=lib.Z3_eval_smtlib2_string(c,st.encode()).decode();print(out,'secs',time.time()-t,flush=True)
 if out.startswith('sat'):
  out=lib.Z3_eval_smtlib2_string(c,('(get-value ('+' '.join(v+str(i) for v in ['a','b'] for i in range(64))+'))').encode()).decode();print(out,flush=True)
  A=sorted(int(i) for i in re.findall(r'\(a(\d+) true\)',out)); B=sorted(int(i) for i in re.findall(r'\(b(\d+) true\)',out));check(A,B)
