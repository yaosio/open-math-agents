"""Check actual sorting paths hit the generated quartic root set, not
just a bounded number of runs. Random tests independent of the proof."""
from quartic_roots import *
from sort_to_root import normalize,path
from time import monotonic
from random import Random
def go_test(N,tries,pa,pb):
 amb,rootK,exc=go(N,pa,pb);ambK={key(h)for h in amb};R=Random(737+N);st=time.monotonic();done=Counter();steps=0;maxsteps=0
 for _ in range(tries):
  V=normalize(tuple(R.randrange(3)for _ in range(N)));v=tuple(x%5 for x in V)
  if key(v) in exc:done['exception source']+=1;continue
  B=[b for b in set(range(5))-set(v[1:])if free((b,)+v[1:])]
  assert len(B)==1,(V,B)
  b=B[0];prevH=None;size=0
  for W in path(V,b,threshold=None):
   H=(b,)+tuple(a%5 for a in W[1:]);size+=1
   if key(H) in ambK:
    assert prevH is not None and key(prevH) in rootK,('preambiguity root missing',prevH,H)
    done['preambiguity']+=1;break
   prevH=H
  else:
   assert key(prevH) in rootK,('sorted root missing',prevH,V)
   done['sorted root']+=1
  steps+=size-1;maxsteps=max(maxsteps,size-1)
 print(N,done,'all rooted',sum(done.values()),'steps',steps,'max',maxsteps,'sec',round(monotonic()-st,3),flush=True)
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):go_test(n,300,pa,pb)
