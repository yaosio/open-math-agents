from roots_global import *
from attach_exceptions import normalized_sources
from weak_hub_test import good
from rich_entry import rich
def direct(w,bad):
 for b in (3,4):
  if b==w[0]:continue
  h=(b,)+w[1:]
  if not free(h):continue
  if b==3 and good(h):return 'coherent marker hub'
  if rich(h) and word_source(h) is not None and key(h)not in bad:return 'consistent private rich'
 return None
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):
  bad,RK,exc,R=go(n,pa,pb);C=Counter();st=time.monotonic();un=[]
  for k in exc:
   e=next((a for w in normalized_sources(k)if (a:=direct(w,bad))is not None),None)
   C[e]+=1
   if e is None:un.append(k)
  print(n,'exception sources direct to hub',C,'sec',round(time.monotonic()-st,3),flush=True)
