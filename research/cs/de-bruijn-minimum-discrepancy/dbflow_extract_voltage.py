import json,itertools,sys,numpy as np,collections
from dbflow_voltage import voltage_gcd
p=sys.argv[1];D=json.load(open(p));w=D['word'];C=D['C'];k=len(C);n=int(round(np.log(len(w))/np.log(k)));assert len(w)==k**n
N=len(w);ww=w+w[:n-1];idx=next(i for i in range(N)if ww[i:i+n]==[0]*n);w=w[idx:]+w[:idx]
P=[0]*k;rows={}
for i,a in enumerate(w):
    h=tuple(w[(i+j)%N]for j in range(1-n,0));r=h[0];lab=tuple((v-r)%k for v in h+(a,))
    Y=[P[b]+C[b]for b in range(k)];y0=Y[r];Y=tuple(Y[(b+r)%k]-y0 for b in range(k))
    if lab in rows:assert rows[lab]==Y
    rows[lab]=Y;P[a]+=1
print('unique labels',len(rows),'potentials',len(set(rows.values())))
for h in itertools.product(range(k),repeat=n-2):
    print('history',h)
    for a in range(k):
        print(a,rows[(0,)+h+(a,)])
json.dump({'C':C,'rows':[[list(k),list(v)]for k,v in sorted(rows.items())]},open(p.replace('.json','-rows.json'),'w'))
