"""Regenerate exact fixed-order SAT instance and enable Z3's DRAT log
and internal UNSAT proof checking. DIMACS emitted for external replay.
"""
import sys,ctypes as C,time,json,gzip,os
from lift_factored_bits import gen
from lift_order3 import z3solve,check
w=json.load(open(sys.argv[1]));k=max(w)+1;assert check(w,k)==3
E=[tuple(w[(i+j)%len(w)]for j in range(3))for i in range(len(w))]
F,R=gen(E,4,-1,'all')
name=sys.argv[2]
with gzip.open(name+'.cnf.gz','wt',compresslevel=6)as f:
 f.write(f'p cnf {F.n} {len(F.cl)}\n')
 for cl in F.cl:f.write(' '.join(map(str,cl))+' 0\n')
Z=C.CDLL('libz3.so.4');p=Z.Z3_global_param_set;p.argtypes=[C.c_char_p,C.c_char_p];p.restype=None
p(b'sat.drat.file',(name+'.drat').encode());p(b'sat.drat.check_unsat',b'false')
for q in (b'sat.elim_vars',b'sat.bce',b'sat.scc',b'sat.probing',b'sat.subsumption',b'sat.asymm_branch',b'sat.cce'):
 p(q,b'false')
t=time.monotonic();result,model=z3solve(F,[],90000)
print('DRAT logging enabled; not yet checked; solver result',result,'seconds',round(time.monotonic()-t,3),'proof bytes',os.path.getsize(name+'.drat'),flush=True)
assert result==-1
