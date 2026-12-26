#!/usr/bin/env python3
"""Exact SAT model for six Sidon quotient fibers with five F8 spread lines and one ten-set."""
import sys,itertools,json,ctypes,time,pathlib
def mul(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a&8:a^=0b1011
 return r
# q=F2^4: six-element Sidon set / (16,6,2) difference set
Q=next(s for s in itertools.combinations(range(16),6) if s[0]==0 and len({a^b for a,b in itertools.combinations(s,2)})==15)
# kernel coordinate index x+8y.
def L(s):return [x+8*mul(x,s) for x in range(8)] if s is not None else [8*y for y in range(8)]
selected=[None,0,1,2,3]
omitted=[4,5,6,7]
def v(i):return f'x{i}'
def lineclasses(s):
 eq=set(L(s));ret=[]
 for x in range(64):
  a=frozenset(y^x for y in eq)
  if a not in ret:ret.append(a)
 assert len(ret)==8
 return ret
def encode():
 l=['(set-logic QF_FD)','(set-option :produce-models true)','(set-option :timeout 180000)']
 l += [f'(declare-fun {v(i)} () Bool)' for i in range(64)]
 l += ['(assert ((_ pbeq 10 '+' '.join(['1']*64)+') '+' '.join(map(v,range(64)))+'))']
 # must contain a pair differing by d=1+8*4; normalize that pair to origin.
 l += [f'(assert {v(0)})',f'(assert {v(33)})']
 for s in selected:
  for line in lineclasses(s):l.append('(assert (or '+' '.join(map(v,sorted(line)))+'))')
 for s in omitted:
  for d in L(s)[1:]:
   pairs=[(a,a^d) for a in range(64) if a<(a^d)]
   l.append('(assert (or '+' '.join(f'(and {v(a)} {v(b)})' for a,b in pairs)+'))')
 l+=['(check-sat)','(get-value ('+' '.join(map(v,range(64)))+'))']
 return '\n'.join(l)
def check(T):
 assert len(T)==10
 assert all(set(T)&line for s in selected for line in lineclasses(s))
 dif={a^b for a,b in itertools.combinations(T,2)}
 assert all(d in dif for s in omitted for d in L(s)[1:])
 S=[(q<<6)|t for q,s in zip(Q[:5],selected) for t in L(s)]+[(Q[5]<<6)|t for t in T]
 assert len(S)==len(set(S))==50 and 0 in S
 assert len({a^b for a,b in itertools.combinations(S,2)})==1023
 print('SOLUTION',Q,T,S,flush=True)
 json.dump({'columns':[s for s in S if s]},open('radius2/agent-sixfibers-solution.json','w'))
if __name__=='__main__':
 st=encode();pathlib.Path('radius2/agent-sixfibers.smt2').write_text(st)
 lib=ctypes.CDLL('libz3.so.4')
 lib.Z3_mk_config.restype=ctypes.c_void_p
 lib.Z3_mk_context.argtypes=[ctypes.c_void_p];lib.Z3_mk_context.restype=ctypes.c_void_p
 lib.Z3_eval_smtlib2_string.argtypes=[ctypes.c_void_p,ctypes.c_char_p];lib.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
 t=time.time();c=lib.Z3_mk_context(lib.Z3_mk_config());print('quotient',Q,'SMT bytes',len(st),flush=True)
 out=lib.Z3_eval_smtlib2_string(c,st.encode()).decode();print(out,'secs',time.time()-t,flush=True)
 if out.startswith('sat'):
  import re
  T=sorted(int(a) for a in re.findall(r'\(x(\d+) true\)',out));check(T)
