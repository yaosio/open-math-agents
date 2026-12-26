import json,collections
from pathlib import Path
def nullspace(rows,k):
 p={}
 for a in rows:
  while a:
   j=a.bit_length()-1
   if j in p:a^=p[j]
   else:p[j]=a;break
 out=[]
 for i in range(k):
  if i in p:continue
  u=1<<i
  for j,a in sorted(p.items()):
   if (a&u).bit_count()%2:u|=1<<j
  assert all((a&u).bit_count()%2==0 for a in p.values())
  out.append(u)
 return out
for d in (9,):
 n=d-1;N=1<<n;c=collections.Counter();out=[]
 mons=[x for x in range(1,N)if x.bit_count()<=2];M=[sum((1<<j)for j,m in enumerate(mons)if x&m==m)for x in range(N)]
 for i,m in json.load(Path(__file__).with_name(f'triply-even-20-28-dim{d}.json').open()):
  F=[sum(v*(-1)**((x&a).bit_count()%2)for a,v in m)for x in range(N)]
  mask=sum(1<<x for x,v in enumerate(F)if not v)
  B=nullspace([M[x]for x,v in enumerate(F)if v],len(mons));c[len(B)]+=1
  Q=[sum(1<<x for x,a in enumerate(M)if (a&b).bit_count()%2)for b in B]
  vals=[0]
  for q in Q:vals+=[v^q for v in vals]
  K=N-mask.bit_count()-1;tmax=max(a.bit_count() for a in vals)
  pairs=[]
  if 6*tmax+4*K>=5*N-76:
   pairs=[(0,0)]
   print("coarse survives",i,K,tmax,collections.Counter(a.bit_count() for a in vals))
  if len(B)>=14:print(d,i,len(B),len(pairs),flush=True)
  if pairs:out.append((i,m,[[hex(a),hex(b)]for a,b in pairs]))
 print(d,'null dims',c,'surviving shapes',len(out),'pairs',sum(len(a[2])for a in out),flush=True)
 Path(__file__).with_name(f'triply-even-20-28-quad{d}.json').write_text(json.dumps(out))
