from importlib.machinery import SourceFileLoader
import json,math
s=SourceFileLoader('s','lts-2300-dec23/revisit-paid-path.py').load_module()
def dead(n):
 seen=set();path=[]
 def dfs(Z,rows):
  if math.gcd(n,Z)==1:return None
  key=Z,rows
  if key in seen:return None
  seen.add(key);R=dict(rows);moves=[]
  for p,k in s.fac(Z):
   e=R.get(p,0)
   for d in range(1,k+1):
    num=Z*s.G(p,e+d);den=p**d*s.G(p,e)
    if num%den==0:moves.append((p,e,d,num//den))
  if not moves:
   m=math.prod(p**e for p,e in rows)
   return dict(n=n,m=m,Z=Z,rows=rows,path=list(path),stock=s.fac(Z))
  for p,e,d,W in moves:
   path.append((p,e,d,Z,W))
   r=dfs(W,tuple(sorted((R|{p:e+d}).items())))
   if r:return r
   path.pop()
  return None
 return dfs(n,())
for n in range(1,1000):
 r=dead(n)
 if r:print(json.dumps(r),flush=True);break
