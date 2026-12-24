"""One independently powered row in a coupled two-source bank.
The power choices are made from exact target credit, then all helper
debts are verified simultaneously (including cyclic financing)."""
from pathlib import Path
exec((Path(__file__).parent/'revisit-lowcarry-twosource.py').read_text().split('out=[];remaining=[]')[0].split('def try_pair')[0])
# Prefer a base whose powered numerator actually steers a target.
bases=list(map(int,primerange(3,100)))
def close(p,q,base,R):
 C=set();todo=list(R)
 for r in todo:
  if r in C or r in (2,p,q,base) or (r+1)%p==0 or (r+1)%q==0:continue
  C.add(r);todo.extend(fac(r+1))
 return C
@lru_cache(None)
def power_candidates(p,q,J,K):
 out=[]
 for s in bases:
  if s in (p,q):continue
  for f in range(2,41):
   c,d=credit(s,f+1,p),credit(s,f+1,q)
   if c<=J and d<=K and (c or d):out.append((s,f,c,d))
 return tuple(sorted(out,key=lambda z:(z[1],z[0])))
def try_power(p,q,a,b):
 for z in range(1,15):
  for u in range(max(0,z-7),min(7,z)+1):
   w=z-u;x=a+u;y=b+w
   J=u-credit(q,y+1,p);K=w-credit(p,x+1,q)
   if min(J,K)<0 or J==K==0:continue
   F=g(p,x+1)*g(q,y+1)
   S=(roots(p,x+1)|roots(q,y+1))-{p,q,2}
   for s,f,c,d in power_candidates(p,q,J,K):
    # This is just a search filter, not a necessary condition:
    if s not in S and s>13:continue
    Q=g(s,f+1);U=roots(s,f+1)
    R=close(p,q,s,S|U)
    budget=v(F,2)+v(Q,2)+sum(v(r+1,2) for r in R)
    for L in range(1,budget+12):
     JP=J-c-credit(2,L,p);KQ=K-d-credit(2,L,q)
     if min(JP,KQ)<0:continue
     B=roots(2,L)
     N=close(p,q,s,R|B)
     Z=v(F,2)+v(Q,2)+sum(v(r+1,2) for r in N)
     if L-1>Z+8:continue
     C=(S|B|U|{r for t in N for r in fac(t+1)})-N-{p,q,2,s}
     C=[r for r in C if v(r+1,p)<=JP and v(r+1,q)<=KQ and ((r+1)%p==0 or (r+1)%q==0)]
     if JP==KQ==0:menus=[()]
     else:menus=(t for k in (1,2) for t in itertools.combinations(C,k) if sum(v(r+1,p) for r in t)==JP and sum(v(r+1,q) for r in t)==KQ)
     for T in menus:
      V=N|set(T)
      if L-1>Z+sum(v(t+1,2) for t in T):continue
      W=F*g(2,L)*Q*math.prod(t+1 for t in V)
      H=s**f*math.prod(V)
      if W%H:continue
      return x,y,L,s,f,tuple(sorted(V))
 return None
out=[];remaining=[]
for r in csv.DictReader(open('revisit-lowcarry-twosource-residual.csv')):
 p,q,a,b=map(int,[r[x] for x in ('p','q','a','b')])
 Z=try_power(p,q,a,b)
 if Z:out.append((p,q,a,b,*Z[:5],';'.join(map(str,Z[5]))))
 else:remaining.append((p,q,a,b))
 if (len(out)+len(remaining))%20==0:print('checked',len(out)+len(remaining),'successes',len(out),flush=True)
with open('revisit-lowcarry-powered-twosource.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','a','b','x','y','binary_length','powered_base','powered_exponent','bank']);w.writerows(out)
with open('revisit-lowcarry-powered-twosource-residual.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['p','q','a','b']);w.writerows(remaining)
print('powered two-source successes',len(out),'remaining',len(remaining),'pairs',len({(p,q) for p,q,_,_ in remaining}))
