"""Check actual symbolic core contacts into the explicitly connected
colored root network; do not assume core-overlap labels are compatible."""
from roots_global import *
from pathlib import Path
from collections import Counter,defaultdict
sys.path.insert(0,str(Path(__file__).parent/'core'))
from db_A_pair_gadget import decode,encode
def go(N,pa,pb):
 bad,RK,exc,R=go_roots(N,pa,pb);st=time.monotonic()
 colors={};words={}
 def add(h):
  h=tuple(h);k=key(h);g=(sum(h)-N)%5
  if k in colors:assert colors[k]==g,(h,k)
  colors[k]=g;words[k]=h
 for h in R:add(h)
 for n in ['root-connect-paths','halo-bridges']:
  for path in json.load(open(f'{n}-{N}.json')):
   for h in path:add(h)
 core=json.load(open(f'core/dbsymbolic-core-{N}-5.json'))
 Q={int(s)for s in core['next']};Z={int(s):tuple(z)for s,z in core['buffers'].items()}
 ck=defaultdict(set)
 for s in Q:ck[key(tuple(decode(s,N)))].add(Z[s])
 ov=set(ck)&set(colors)
 print(N,'network total',len(colors),'core orbits',len(ck),'overlap',len(ov),'varying overlap',sum(len(ck[k])>1 for k in ov),flush=True)
 for anchor in range(5):
  cnt=[];witness=[];bd=set()
  incompatible=[]
  def star(d):return tuple(1+(a==anchor)-(a==(anchor+d)%5)for a in range(5))
  for k in ov:
   if ck[k]!={star(colors[k])}:incompatible.append(k)
  for cyc in core['cycles']:
   E=[]
   for s in cyc:
    w=tuple(decode(s,N));z=Z[s]
    for a in range(5):
     if a==w[0]:continue
     u=(a,)+w[1:];k=key(u)
     if k in ck:continue
     if free(u):bd.add(k)
     if k not in colors:continue
     zz=list(z);zz[(w[0]+1)%5]+=1;zz[(a+1)%5]-=1
     if tuple(zz)==star(colors[k]):E.append((s,encode(u),colors[k]))
   cnt.append(len(E));witness.append(E[:1])
  print('anchor',anchor,'incompatible overlaps',len(incompatible),'contacts by core cycle',cnt,'boundary free orbits',len(bd),'missing from network',len(bd-set(colors)),flush=True)
 print('overlap keys',[(k,colors[k],list(ck[k]))for k in ov][:10],flush=True)
go_roots=__import__('roots_global').go
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for N in map(int,sys.argv[1:]):go(N,pa,pb)
