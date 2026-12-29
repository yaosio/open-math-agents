"""Exact best-overlap alignment of two five-trit projection sets via coordinate-permutation and translation bitplanes."""
import numpy as np,itertools,time,json,tarfile
from mixed_projection_isometry import F,M,weights
# M contains all isometries fixing all-zero word. Remaining 3^5 translations.
T=np.array([((F+x)%3)@weights for x in F],dtype=np.int16)
def align(A,B):
 a=np.zeros(243,dtype=np.int8);a[np.array(A)]=1
 yp=M[:,np.array(B)]
 # 3840 x99 mapped points; translate all in batches for memory.
 best=(-1,None,None)
 for off in range(0,len(M),128):
  q=yp[off:off+128]
  # all translations for each fixed-zero image, compute intersection directly
  v=a[T[:,q]].sum(axis=2)
  j,k=np.unravel_index(v.argmax(),v.shape)
  s=int(v[j,k])
  if s>best[0]:best=s,off+k,j
 n,k,j=best;R=tuple(sorted(map(int,T[j,M[k,np.array(B)]])));assert len(set(A)&set(R))==n
 return n,R
def ids(P):return sorted({sum(int(x)*3**(4-i) for i,x in enumerate(w)) for w in P})
if __name__=='__main__':
 G=json.load(open('/tmp/a373-mixed-proj-isometry.json'));lines=open('/tmp/a373-cameron-examples100.txt').read().splitlines()
 mixed=[(f'mixed-{g[0]}',ids(w[3:] for w in lines[g[0]].split())) for g in G]
 old=[]
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  for i in range(1,4):
   W=[tuple(map(int,l)) for l in tar.extractfile(f'orbseed-{i}.txt').read().decode().splitlines() if len(l)==7]
   for coords in [(0,1),(0,2)]:old.append((f'orbseed-{i}-{coords[0]}{coords[1]}',ids([tuple(w[k] for k in range(7) if k not in coords) for w in W])))
 data=[]
 # Focus four mixed vs real seed sets, bounded exact alignment
 for (na,A),(nb,B) in [(old[4],mixed[-1]),(old[4],mixed[0]),(old[0],mixed[-1]),(mixed[0],mixed[-1]),(old[0],old[4]),(old[2],old[4])]:
  t=time.monotonic();s,R=align(A,B);U=sorted(set(A)|set(R));print(na,nb,'overlap',s,'union',len(U),'sec',time.monotonic()-t,flush=True)
  data.append(dict(a=na,b=nb,overlap=s,union=U,first=A,second=R));json.dump(data,open('/tmp/a373-projection-union-align.json','w'),indent=2)
