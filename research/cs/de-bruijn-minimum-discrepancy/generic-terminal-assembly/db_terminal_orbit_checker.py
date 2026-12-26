"""Independent representative-level checker of GenericAssembly's
terminal hypotheses, using cyclic difference necklaces. It never
expands ordinary uniform/star orbits to all their states.
Mathematical facts: FiveDelta.same_of_delta/delta_rotate, GenericRegister
forced_representative/free_cycle, GenericReservoirFinal terminal theorem.
Non-star special boundary orbits and core states checked explicitly.
Ordinary Python certificate, not a Lean execution of the certificate."""
import json,itertools,sys,time,collections
from db_A_pair_gadget import decode,encode
from db_forced_profile import missing_phase
def check(path):
 start=time.perf_counter();d=json.load(open(path));n=d['n'];k=5;m=5**(n-1);F=lambda s:s%m*5+(s//m+1)%5
 def key(s):
  w=decode(s,n);ds=[(w[-1]-w[0]-1)%5]+[(w[i-1]-w[i])%5 for i in range(1,n)]
  # n small; exact minimal cyclic rotation, no hash collisions.
  return min(encode(ds[i:]+ds[:i])for i in range(n))
 dcore=d['core'];cp={int(s):t for s,t in dcore['next'].items()};cz={int(s):tuple(z)for s,z in dcore['buffers'].items()}
 assert set(cp)==set(cz)==set(cp.values())
 corekeys={key(s)for s in cp};assert all(F(s)in cp for s in cp)
 cycles=dcore['cycles'];coreid={s:i for i,q in enumerate(cycles)for s in q}
 assert set(coreid)==set(cp)and sum(map(len,cycles))==len(cp)
 for q in cycles:assert all(cp[s]==q[(i+1)%len(q)]for i,s in enumerate(q))
 def safe(s,z):
  w=decode(s,n);assert min(z)>=0 and sum(z)==5
  H=[w.count(a)+z[a]for a in range(5)]
  assert max(H)<=n and all(2<=H[a]+H[(a+1)%5]<=n+2 for a in range(5))
 def transfer(s,t,z,zz):
  assert s%m==t%m
  v=list(z);v[(s//m+1)%5]+=1;v[(t//m+1)%5]-=1
  assert tuple(v)==zz
 for s,t in cp.items():
  safe(s,cz[s]);v=list(cz[s]);v[(s//m+1)%5]+=1;v[t%5]-=1;assert tuple(v)==cz[t] and s%m==t//5
 keys={};ncore=len(cycles);pure=key(0);count=collections.Counter();special=[]
 for o,(s,z) in enumerate(d['ordinary'],ncore):
  K=key(s);z=tuple(z);assert K not in keys and K not in corekeys
  keys[K]=(o,z);assert min(z)>=0 and sum(z)==5
  if z==(1,)*5:
   assert K!=pure;count['uniform']+=1
  elif sum(abs(a-1)for a in z)==2:
   assert not missing_phase(decode(s,n),5);count['star']+=1
  else:
   count['explicit']+=1;special.append(s)
   q=s
   while True:
    safe(q,z);q=F(q)
    if q==s:break
 def find(s):
  if s in coreid:return coreid[s],cz[s]
  return keys[key(s)]
 # Cover every forced orbit without expanding its phase cycle.
 for w in itertools.product(range(3),repeat=n):assert key(encode(w)) in keys or key(encode(w)) in corekeys
 # Boundary of every nonflexible core or ordinary orbit.
 for s in cp:
  for b in range(5):find(b*m+s%m)
 ps=[5**i for i in range(n)]
 for s in special:
  for p in ps:
   a=s//p%5
   for b in range(5):find(s+(b-a)*p)
 root=coreid[0];grown={root}
 for s,t in d['swaps']:
  o,z=find(s);q,zz=find(t);assert o in grown and q not in grown
  transfer(s,t,z,zz);grown.add(q)
 assert len(grown)==ncore+len(keys)
 print('REPRESENTATIVE CHECK PASS',n,'nodes',len(grown),'ordinary',dict(count),'core states',len(cp),'ternary reps',3**n,'swaps',len(d['swaps']),'sec',round(time.perf_counter()-start,3),flush=True)
if __name__=='__main__':
 for f in sys.argv[1:]:check(f)
