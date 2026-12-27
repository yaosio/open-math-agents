import json,collections
from a50_mod3_seed_fourier_flats import g
A=json.load(open('a50-order3-seven-holes.json'))
r=[0]*1024
for i,x in enumerate(A):
 for y in A[:i]:r[x^y]+=1
for i in range(1,1024):r[i]-=1
R=[v%3 for v in r]
def walsh(v):
 a=v.copy();n=len(a);k=1
 while k<n:
  for i in range(0,n,2*k):
   for j in range(i,i+k):
    x,y=a[j],a[j+k];a[j]=x+y;a[j+k]=x-y
  k*=2
 return a
def main():
 certs=json.load(open('a50-mod3-seed-marginal-min.json'))
 # each bad two-dimensional cert covers its orthogonal centroid subspace
 def mask(a,b):return sum(1<<c for c in range(1024) if not ((a&c).bit_count()%2 or (b&c).bit_count()%2))
 cache={};full=(1<<1024)-1
 outcomes=collections.Counter();survivors=[];proofs=[]
 for line in open('a50-mod3-seed-fourier4.out'):
  _,x,z,*Q=line.split();x=int(x);Q=list(map(int,Q));RR=R.copy()
  if 0 in Q:outcomes['zero coefficient']+=1;continue
  for y in Q:RR[y]=(RR[y]-g[x]*(1-2*((x&y).bit_count()%2)))%3
  sw=walsh(RR);M=(202-sum(RR))//3
  assert (202-sum(RR))%3==0
  if M<0:outcomes['mass']+=1;continue
  # independently verify full Fourier residues (0 or2 except augmentation1)
  assert sw[0]%3==1 and all(a%3 in (0,2)for a in sw[1:])
  F={u:(-6-sw[u])//3 for u in range(1,1024)if sw[u]%3==0};F[0]=M
  covered=0;cs=[]
  def test(a,b):
   nonlocal covered
   if a not in F or b not in F or a^b not in F:return
   aa,bb,cc=F[a],F[b],F[a^b];nums=[M+aa+bb+cc,M-aa+bb-cc,M+aa-bb-cc,M-aa-bb+cc]
   if min(nums)>=0 and all(v%4==0 for v in nums):return
   k=(a,b)
   if k not in cache:cache[k]=mask(a,b)
   hit=cache[k]
   if hit&~covered:cs.append((a,b));covered|=hit
  for L in certs:test(L[1],L[2])
  if covered==full:outcomes['old seven certs']+=1;proofs.append((x,Q,cs));continue
  ff=sorted(F)
  for i,a in enumerate(ff):
   if not a:continue
   for b in ff[i+1:]:
    if a^b<b:continue
    test(a,b)
    if covered==full:break
   if covered==full:break
  if covered==full:outcomes['new marginals']+=1;proofs.append((x,Q,cs));continue
  outcomes['survived']+=1;survivors.append((x,Q,[c for c in range(1024)if not covered>>c&1]))
 print(outcomes)
 json.dump({'proofs':proofs,'survivors':survivors},open('a50-mod3-seed-fourier4-certs.json','w'))
if __name__=='__main__':main()
