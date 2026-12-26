"""Explicit phased path for 1 2^a 0^b 3^c with mean one.
Put a rare 4 at a carefully chosen zero position, at a cut divisible
by five. Rotate to that marker; add a 1 before the old 2 and another
2 after it. A head edit 4->3 enters the coherent ordered marker hub.
All contacts are checked symbolically for every pump value.
"""
from connected_reuse_search import *
from verify_halo_paths import edit,endpoint
from canonical_U_symbolic import gap_coeff

def build(S,j):
 (x,one,Z),(a,A,P),(b,B,Q),(c,C,R)=S;assert (x,a,b,c)==(1,2,0,3)and one==1
 assert (1+A+j)%5==0 and all(p%5==0 for p in P)
 H=(S[0],S[1],(0,j,Z),(4,1,Z),(0,B-j-1,Q),S[3]);assert B-j-1>=2
 V=((4,1,Z),(0,B-j-1,Q),(3,C,R),(2,1,Z),(3,A,P),(1,j,Z));assert same(H,V)and gap(H)==gap(V)
 W=V[:2]+((1,1,Z),(3,C-1,R))+V[3:]
 X=W[:5]+((2,1,Z),(3,A-1,P))+W[6:]
 Y=((3,1,Z),)+X[1:]
 assert edit(S,H)and edit(V,W)and edit(W,X)and edit(X,Y)
 return [S,H,V,W,X,Y]

def solve(n):
 P=Palette();C=Inclusion();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    T=cv(T)
    if tuple(z)!=(1,)*5:I[signature(T)[0]].append(T)
 def block(S):return might_core(S)or may_collide(S,PROMO)or any(may_collide(S,T)for T in I[signature(S)[0]])
 for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json'):
  if not Path(f).exists():continue
  for p in json.load(open(f)):
   for v in p[1::2]if 'canonical' in f else p[1:-1]:assert P.add(cv(v))
 for stem,k,p in json.load(open(f'merged-fullnohead-exception-attached-{n}.json')):
  for v in p[2:-1]:assert P.add(cv(v))
 for p,hit in json.load(open(f'nohead-final-verified-{n}.json')):
  for v in p[2:-1]:assert P.add(cv(v))
 assert P.add(PROMO)
 for s,p,hit in json.load(open(f'promotion-attached-{n}.json')):
  for v in p[1:-1]:assert P.add(cv(v))
 for v in json.load(open(f'promotion-universal-path-{n}.json'))[1:]:assert P.add(cv(v))
 for f in ('tail-pair','tail-pair-retry'):
  for s,h,v,p,hit in json.load(open(f'{f}-attached-{n}.json')):
   for x in [h,v]+p[1:-1]:assert P.add(cv(x))
 A=[];U=[]
 for s in map(cv,json.load(open('nohead-other-pilot.json'))):
  if tuple(a for a,l,P in s)!=(1,2,0,3):continue
  found=None
  for j in range(2,s[2][1]-2):
   if (1+s[1][1]+j)%5:continue
   H=build(s,j);local=Palette();ok=True
   for x in H[1:]:
    if block(x)or not permitted(x)[0]or P.conflict(x)is not None or not local.add(x):ok=False;print('failed',j,'node',x,'audit',permitted(x)[0],'palette',P.conflict(x)is not None,'blocked',block(x),flush=True);break
   if ok and good(full(H[-1])) and canon_ok(tuple((a,1,P)for a,P in zip(*expand_base(H[-1])))):
    for x in H[1:]:assert P.add(x)
    found=H;break
  if found:A.append(found);print('verified explicit path',s,flush=True)
  else:U.append(s)
 print('four-run repair',n,len(A),'remaining',len(U),flush=True)
 json.dump(A,open(f'four-run-attached-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'four-run-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':solve(int(sys.argv[1]))
