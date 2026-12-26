"""Test the forced-orbit graph using three-edit marker detours.
Each detour preserves the representative's letter sum modulo 5, so both
forced endpoints may have uniform buffer. Intermediate free orbits
receive successive star depths. Graph connectivity alone does not
guarantee consistent choices of colors on all intermediates."""
import json,itertools,sys,time,collections
from db_A_pair_gadget import encode,decode
def go(n):
 st=time.perf_counter();m=5**(n-1);F=lambda s:s%m*5+(s//m+1)%5
 D=json.load(open(f'dbterminal-sparse-{n}-5.json'))
 oid={int(s):-1 for s in D['core']['next']};forced=[];star={}
 for o,(s,z) in enumerate(D['ordinary']):
  a=s
  while a not in oid:oid[a]=o;a=F(a)
  assert a==s
  if z==[1]*5:star[o]=0 # chosen uniform is not necessarily forced
 # Actual forced classification via ternary reps, not chosen buffer.
 rep={}
 for w in itertools.product(range(3),repeat=n):
  s=encode(w);o=oid[s]
  if o>=0:rep.setdefault(o,s)
 forced=set(rep);parent={o:o for o in forced}
 def root(o):
  while parent[o]!=o:parent[o]=parent[parent[o]];o=parent[o]
  return o
 edges=set();powers=[5**(n-1-i)for i in range(n)];witness=collections.defaultdict(list)
 # One normalized ternary representative per orbit suffices for a
 # sound lower estimate; alternate phases may produce more bridges.
 for o,s in rep.items():
  w=decode(s,n)
  for i,j in itertools.permutations(range(n),2):
   a,b=w[i],w[j]
   for c in range(3):
    if c==a:continue
    d=(a+b-c)%5
    if d>=3 or d==b:continue
    t=s+(c-a)*powers[i]+(d-b)*powers[j];v=oid[t]
    if v<0 or v==o:continue
    assert v in forced
    for z in (3,4):
     r=s+(z-a)*powers[i];u=r+(d-b)*powers[j];p=oid.get(r,-1);q=oid.get(u,-1)
     if p<0 or q<0 or p in forced or q in forced:continue
     if p==q and (z-a)%5!=(z-c)%5:continue
     E=tuple(sorted((o,v)))
     if E not in edges:
      edges.add(E);parent[root(o)]=root(v)
     W=[s,r,u,t,(z-a)%5,(z-c)%5]
     if len(witness[E])<8 and W not in witness[E]:witness[E].append(W)
 sizes=collections.Counter(root(o)for o in forced);cnt=collections.Counter(sizes.values());single=[decode(rep[o],n)for o in forced if sizes[root(o)]==1]
 print(n,'forced',len(forced),'edges',len(edges),'components',len(sizes),'largest',sorted(sizes.values(),reverse=True)[:16],'hist',sorted(cnt.items())[:20],'isolated',single[:15],'sec',round(time.perf_counter()-st,3),flush=True)
 json.dump({'reps':rep,'edges':[[*e,*v]for e,V in witness.items()for v in V],'components':{o:root(o)for o in forced}},open(f'dbforced-bridge-multi-{n}.json','w'))
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):go(n)
