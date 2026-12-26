"""Exact small-order K7 global constant-star palette feasibility for fixed
two-pair local cores. All free orbits and every same-tail core contact,
no path-depth restriction. One uniform root and a decreasing-rank
certificate for connected selected free orbit graph.
"""
from agent_k7_small_core_exits import *
import ctypes,ctypes.util
from itertools import product
from time import monotonic
COL=[(0,0)]+[(a,d)for a in range(K)for d in range(K)if a!=d];CID={c:i for i,c in enumerate(COL)};MISSING=len(COL)
def smt(op,*xs):return '('+op+' '+' '.join(map(str,xs))+')'
def OR(xs):return 'false'if not xs else xs[0]if len(xs)==1 else smt('or',*xs)
def AND(xs):return 'true'if not xs else xs[0]if len(xs)==1 else smt('and',*xs)
def run(N):
 seen=set();W=[]
 for w in product(range(K),repeat=N):
  if w in seen:continue
  O=orbit(w);seen.update(O)
  if free(w):W.append(min(O))
 W=sorted(W);I={w:i for i,w in enumerate(W)};m=len(W)
 T=[t for t in product((1,2),repeat=N-2)if set(t)=={1,2}]
 S=[starts(t)for t in T];B=['(set-option :timeout 30000)','(set-logic QF_LIA)']
 for i in range(m):
  B.extend([f'(declare-const c{i} Int)',f'(declare-const r{i} Int)',f'(assert (and (<= 0 c{i}) (<= c{i} {MISSING}) (<= 0 r{i}) (< r{i} {m})))',
   f'(assert (=> (and (< c{i} {MISSING}) (= r{i} 0)) (= c{i} 0)))'])
 for j,t in enumerate(T):
  z=OR([f'(= c{I[w]} {CID[c]})'for w,c,e in S[j]])
  B.append(f'(assert {z})')
 for i,w in enumerate(W):
  E={}
  for v,d,e in edges(w):
   j=I[v]
   if i!=j:E.setdefault(j,set()).add(d)
  for c,cid in CID.items():
   L=[]
   for j,ds in E.items():
    allowed={CID[z]for d in ds for z in options(c,d)}
    if allowed:L.append(AND([f'(< r{j} r{i})',OR([f'(= c{j} {p})'for p in sorted(allowed)])]))
   cond=AND([f'(= c{i} {cid})',f'(> r{i} 0)'])
   B.append(f'(assert (=> {cond} {OR(L)}))')
 B.append('(check-sat)')
 f=f'agent-k7-small-palette-local-{N}.smt2';open(f,'w').write('\n'.join(B)+'\n')
 z3=ctypes.CDLL(ctypes.util.find_library('z3'))
 z3.Z3_mk_config.restype=ctypes.c_void_p;z3.Z3_mk_context.argtypes=[ctypes.c_void_p];z3.Z3_mk_context.restype=ctypes.c_void_p
 z3.Z3_eval_smtlib2_string.argtypes=[ctypes.c_void_p,ctypes.c_char_p];z3.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
 ctx=z3.Z3_mk_context(z3.Z3_mk_config());t=monotonic()
 v=z3.Z3_eval_smtlib2_string(ctx,'\n'.join(B).encode()).decode();print(N,'free orbits',m,'result',v.strip(),'sec',monotonic()-t,flush=True)
 if v.strip()=='sat':
  vals=z3.Z3_eval_smtlib2_string(ctx,('(get-value ('+' '.join(f'c{i} r{i}'for i in range(m))+'))').encode()).decode()
  print(vals,flush=True);json.dump({'words':W,'colors':COL,'values':vals},open(f'agent-k7-small-palette-local-model-{N}.json','w'))
if __name__=='__main__':
 for n in(4,5):run(n)
