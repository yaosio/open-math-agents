# Independent coverage and Walsh check with normalized alpha affine shapes.
import itertools as it,numpy as np
def run(v):
 d=6-v;m=1<<d;L=1<<v
 W=np.array([[1-2*((i&j).bit_count()%2) for j in range(m)] for i in range(m)])
 perm=np.array([[i^j for j in range(m)] for i in range(m)])
 alpha_shapes=([0,1,2,4,8],) if d==4 else ([0,1,2,3,4],[0,0,1,2,4])
 betas=[]
 for p in it.combinations_with_replacement(range(m),5):
  b=np.bincount(p,minlength=m)
  if np.abs(W[1:]@b).max()<5:betas.append(b)
 survivors=0;raw=0
 for aa in alpha_shapes:
  a=np.bincount(aa,minlength=m)
  assert np.abs(W[1:]@a).max()<5
  for b in betas:
   cc=b[perm]@a
   lower=np.maximum(0,(L-cc+1)//2)
   left=22-lower.sum()
   if left<0:continue
   for ex in it.combinations_with_replacement(range(m),left):
    f=lower+np.bincount(ex,minlength=m);raw+=1
    x,y,z=W[1:]@f,2*(W[1:]@a),2*(W[1:]@b)
    if np.any(np.maximum(np.abs(x+8)+np.abs(y+z),np.abs(x-8)+np.abs(y-z))>16):continue
    if np.any(f[perm]@a+8*b<2*L) or np.any(f[perm]@b+8*a<2*L):continue
    g=f[perm]@f+2*(a[perm]@a+b[perm]@b)
    if np.any(g[1:]<8*L):continue
    if (f@f-22)//2+12+(a@a-5)+(b@b-5)+3<4*L-1:continue
    survivors+=1
    assert v==3
    # Choose a character giving D4 split 3/1: each lifted cross capacity is
    # congruent to f[h] modulo 2, hence requires even projected f on tight cells.
    E=2*f+cc-L
    assert np.any((f%2==1)&(E==0)),(a,b,f)
 print('PASS',v,'beta shapes',len(betas),'tested',raw,'survivors',survivors,'all have tight odd F fibre')
run(2);run(3)
