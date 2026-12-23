from pathlib import Path
ns={};exec(Path(__file__).with_name('canonical-pair-probe.py').read_text().split('pairs=')[0],ns)
v,row,roots,factorint,isprime,n_order,prod,gcd=(ns[s] for s in ('v','row','roots','factorint','isprime','n_order','prod','gcd'))
pairs=[(3,7),(3,19),(19,37),(31,61),(37,73),(101,107),(103,109),(109,113),(127,131),(331,661)]
for p,q in pairs:
 d=int(p if q%p==1 else n_order(q,p));e=int(n_order(p,q));a=e-2;b=d-1;found=[]
 cores=[(e,d-1,1),(e-1,d,1),(e-2,d,2)]+([(e-1,d+1,2)] if d==2 else [])
 for x,y,j in cores:
  target=p if j==1 else q;L=int(n_order(2,target));h=L-1;binrow=row(2,L)
  if (v(binrow,p),v(binrow,q))!=((1,0) if j==1 else (0,1)):continue
  core=p**x*q**y*2**h;sigcore=row(p,x+1)*row(q,y+1)*binrow;stock=v(sigcore,2)
  if stock>=h:found.append((x,y,h,[],stock));continue
  R1,_=roots(p,x+1);R2,_=roots(q,y+1);R3,_=roots(2,L);roots0=(R1|R2|R3)-{p,q,2};seen=set();work=list(sorted(roots0));H=[]
  for r in work:
   if r in seen:continue
   seen.add(r)
   if r in {2,p,q} or any(v(r+1,s)>0 for s in (p,q)):continue
   H.append(r);stock+=v(r+1,2)
   if stock>=h:
    m=core*prod(H);sg=sigcore*prod(r+1 for r in H);assert m//gcd(m,sg)==p**a*q**b
    found.append((x,y,h,H,stock));break
   for s in factorint(r+1,limit=3000):
    s=int(s)
    if s<r and s not in seen and s not in {2,p,q} and isprime(s):work.append(s)
 print(p,q,'canonical binary one-credit candidates',found[:2],flush=True)
