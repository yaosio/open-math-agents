from binary_count import *
from cnf_counter import CNF
from pathlib import Path
import subprocess,time,itertools
dummy=Path('/tmp/a373-projection2-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n');t=time.monotonic();total=0
for n in range(1,9):
 C=CNF(0);X=[C.var() for _ in range(n)];b=binsum(C,X);f=Path(f'/tmp/a373-adder-test-{n}.cnf');C.dump(f)
 p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),str(f),'/tmp/a373-global-projected.slots'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 def solve(A):
  p.stdin.write(f'S 2 {len(A)} '+' '.join(map(str,A))+'\n');p.stdin.flush();r=p.stdout.readline().split();return int(r[0])
 for q in itertools.product((0,1),repeat=n):
  a=[x if v else -x for x,v in zip(X,q)];s=sum(q);ans=[v if s>>i&1 else -v for i,v in enumerate(b)]
  assert solve(a+ans)==10;total+=1
  for v in ans:assert solve(a+[-v])==20;total+=1
 p.stdin.write('Q\n');p.stdin.flush();p.wait()
print('exact all n<=8 input assignments with every opposite output bit ruled out;',total,'queries sec',time.monotonic()-t)
