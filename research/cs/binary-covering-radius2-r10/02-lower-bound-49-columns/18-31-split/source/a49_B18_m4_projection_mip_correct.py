import sys,json,collections,numpy as np,time
from scipy.optimize import milp,Bounds,LinearConstraint
k=int(sys.argv[1]);n=1<<k;need=512//n;R=json.load(open(f'a49-B18-m4-k{k}-dual-orbits.json'))
for i,a in enumerate(R):
 t=time.monotonic();C=collections.Counter(a);M=np.array([[8*int(x==y)+C[x^y]for y in range(n)]for x in range(n)],float)
 H=np.array([[(-1)**((j&k).bit_count()%2)for j in range(n)]for k in range(1,n)],float)
 X=H@np.array([C[j]+8*(j==0)for j in range(n)]);lim=13-abs(X)
 ub=np.full(n,7 if k==5 else 5);ub[0]=0 # T fewer than n cells, translate a zero to origin. k5/6 both n>31.
 r=milp(np.zeros(n),integrality=np.ones(n),bounds=Bounds(np.zeros(n),ub),constraints=[LinearConstraint(M,np.full(n,need),np.full(n,np.inf)),LinearConstraint(np.ones((1,n)),[31],[31]),LinearConstraint(H,-lim,lim)],options={'time_limit':2})
 print(i,r.status,r.get('mip_node_count'),round(time.monotonic()-t,3),[int(round(x))for x in r.x]if r.x is not None else None,flush=True)
