import json
A=json.load(open('a50-order3-seven-holes.json'))
R=[0]+[(sum(x^d in A for x in A)//2-1)%3 for d in range(1,1024)]
def sign(x):return (-1)**(x.bit_count()%2)
def check(R,cs):
 M=(202-sum(R))//3;assert (202-sum(R))%3==0 and M>=0
 covered=set()
 for a,b in cs:
  assert 0<a<1024 and 0<b<1024 and a!=b
  # compute actual residue cell sums directly, no Walsh implementation.
  cell=[0]*4
  for x,v in enumerate(R):cell[((a&x).bit_count()%2)+2*((b&x).bit_count()%2)]+=v
  # For gamma zero on a,b, all nontrivial Walsh R values forced -6
  # so projected R actual cells must be 46,52,52,52.
  for u in (a,b,a^b):assert sum(v*sign(u&x)for x,v in enumerate(R))%3==0
  assert any(x>y or (y-x)%3 for x,y in zip(cell,[46,52,52,52]))
  for c in range(1024):
   if sign(a&c)==sign(b&c)==1:covered.add(c)
 assert len(covered)==1024
cs=json.load(open('a50-mod3-seed-marginal-min.json'))
check(R,[(l[1],l[2])for l in cs])
D=json.load(open('a50-mod3-seed-fourier4-certs.json'));assert not D['survivors']
cert={(x,tuple(Q)):cs for x,Q,cs in D['proofs']}
modes=set();excluded=0
for line in open('a50-mod3-seed-fourier4-audit.out'):
 _,x,z,*Q=line.split();x,z=int(x),int(z);Q=tuple(map(int,Q));assert (x,Q) not in modes;modes.add((x,Q))
 if 0 in Q:excluded+=1;continue
 W=sum(sign(x&a)for a in A);g=1 if W%3==0 else -1
 assert z==1024*g*sign(x&Q[0])
 RR=R.copy()
 for q in Q:RR[q]=(RR[q]-g*sign(x&q))%3
 check(RR,cert[x,Q])
assert set(cert)=={(x,Q)for x,Q in modes if 0 not in Q}
print('PASS original residue, all',len(modes),'rank4 modes,',excluded,'illegal at 0,',len(cert),'exact marginal refutations')
