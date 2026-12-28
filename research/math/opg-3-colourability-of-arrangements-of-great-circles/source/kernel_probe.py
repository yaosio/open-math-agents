"""Sample necessary ternary kernel, exact signed component filter, and residual SAT."""
from partition import *

def make_h(piv,n,free,vals):
 h=[0]*n
 for k,v in zip(free,vals):h[k]=v
 for p in sorted(piv,reverse=True):h[p]=(-sum(v*h[k] for k,v in piv[p].items() if k!=p))%3
 return h

def sample(z,number=1000,seed=42):
 P,E,A,F=swept_faces(z);H,T=triangle_rows(F,A);r,piv=rank(H);n=len(P);free=[i for i in range(n) if i not in piv];rng=random.Random(seed)
 # Fix one free variable to zero: adding a common constant to all h preserves compatibility.
 count=passed=solved=0;sizes=[];t0=time.perf_counter();first=None
 for _ in range(number):
  h=make_h(piv,n,free,[0]+[rng.randrange(3) for i in free[1:]])
  count+=1
  assert all(sum(v*h[k] for k,v in row.items())%3==0 for row in H)
  co=collapses(h,E)
  if co is None:continue
  passed+=1;sizes.append(co[0]);part=[h[u]!=h[v] for u,v,s in E];t,cut,m=quotient(n,E,part,True)
  if t is not None:
   assert compatible(h,t,E);solved+=1
   if first is None:first=unht(h,t)
 return {'n':n,'rank':r,'kernel_dim':n-r,'sampled':count,'component_survivors':passed,'real_colorings':solved,'smallest_component_count':min(sizes,default=None),'seconds':time.perf_counter()-t0}
if __name__=='__main__':
 rng=random.Random(58493)
 for n in (8,12,20,26,40):
  z=[(rng.randrange(-1000000,1000001),rng.randrange(-1000000,1000001),1) for _ in range(n)];print(n,sample(z),flush=True)
 z=json.load(open(sys.argv[1]))['integer_normals'];print('26 witness',sample(z),flush=True)
