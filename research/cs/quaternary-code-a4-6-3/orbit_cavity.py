from pathlib import Path
import itertools,sys,time
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from collections import Counter
def dist(a,b):return sum(x!=y for x,y in zip(a,b))
W=[''.join(map(str,w))for w in itertools.product(range(4),repeat=6)]
def solve(f,extra=0):
 C=Path(f).read_text().split();bad={w for i,w in enumerate(C)for v in C[:i] if dist(w,v)<3}
 bad|={v for i,w in enumerate(C)for v in C[:i] if dist(w,v)<3}
 fix=set(C)-bad
 print('seed',f,'bad words',len(bad),'conflicts',sum(dist(w,v)<3 for i,w in enumerate(C)for v in C[:i]),'fixed',len(fix),flush=True)
 # For extra=0 keep all unconflicted seed words. The local cavity comprises
 # every word compatible with the fixed set, not just the original near-code.
 R=[w for w in W if w not in fix and all(dist(w,v)>=3 for v in fix)]
 target=165-len(fix);print('cavity',len(R),'needed',target,flush=True)
 E=[[-i-1,-j-1]for i,w in enumerate(R)for j,v in enumerate(R[:i])if dist(w,v)<3]
 card=CardEnc.atleast(range(1,len(R)+1),target,top_id=len(R),encoding=EncType.seqcounter)
 t=time.monotonic()
 with Solver(name='cadical195',bootstrap_with=E+card.clauses)as s:
  yes=s.solve_limited(expect_interrupt=True)
  print('SAT',yes,'seconds',time.monotonic()-t,flush=True)
  if yes:
   ans=list(fix)+[R[v-1]for v in s.get_model()if 0<v<=len(R)]
   assert len(ans)>=165 and len(set(ans))==len(ans) and all(dist(w,v)>=3 for i,w in enumerate(ans)for v in ans[:i])
   Path('answer-6-3-orbit-cavity.txt').write_text('\n'.join(ans)+'\n');return
for f in sys.argv[1:]:solve(f)
