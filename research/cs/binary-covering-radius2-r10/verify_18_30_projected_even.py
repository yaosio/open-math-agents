"""Pure Python exact replay; no scipy or numpy."""
from pathlib import Path
import json
C=json.loads(Path(__file__).with_name('18_30_projected_even_cert.json').read_text())
W=[[(-1)**((x&y).bit_count()%2)for x in range(128)]for y in range(128)]
for n,m,pat in [(18,4,0),(30,4,0),(18,0,1),(30,0,1)]:
    odd=[64]+[64^(1<<i) for i in range(6)]+[127]
    r=[0]*128
    for i in odd:r[i]=1
    if pat==0:r[0]=6
    else:r[0]=2;r[64]=5
    F=[2*sum(w*x for w,x in zip(row,r))for row in W]
    assert F[0]==28 and set(map(abs,F[1:]))=={4,12,20}
    def signed(x):return x if x%8==n%8 else -x
    b=[0]*128;t=b.copy();b[0]=n;t[0]=48-n
    db=[];dt=[];ds=[]
    for i in range(1,128):
        b[i]=signed(2);t[i]=F[i]//b[i]
        if abs(F[i])!=4:
            alt=signed(abs(F[i])//2);altt=F[i]//alt
            db.append((i,alt-b[i]));dt.append((i,altt-t[i]));ds.append(alt*alt-b[i]*b[i])
    k=len(db)
    A=[[row[i]*d for i,d in db]for row in W]+[[row[i]*d for i,d in dt]for row in W]
    I=[[int(i==j) for j in range(k)]for i in range(k)]
    M=[[-v for v in row]for row in A]+A+[ds,[-v for v in ds]]+I+[[-v for v in row]for row in I]
    rhs=[-sum(x*y for x,y in zip(row,b))for row in W]+[-sum(x*y for x,y in zip(row,t))for row in W]
    for mb in range(m+1):
        last=128*(n+2*mb)-sum(v*v for v in b)
        R=[-x for x in rhs]+[x+128*(1 if m==0 else 4)for x in rhs]+[last,-last]+[1]*k+[0]*k
        c=C[f'{n}-{pat}-{mb}'];z={int(i):v for i,v in c['z'].items()}
        assert all(v>0 for v in z.values())
        assert all(0<=i<len(M)for i in z)
        assert all(sum(M[i][j]*v for i,v in z.items())==0 for j in range(k))
        rr=sum(R[i]*v for i,v in z.items())
        assert rr==c['rhs']<0
        print(n,pat,mb,'exact contradiction',rr)
