from collision_symbolic_bases import *
def expand(S,T,n):
 B=sum(l for a,l,P in S);d=len(S[0][2]);C=[sum(P[i]for a,l,P in S)for i in range(d)]
 def word(s,V):return tuple(a for a,l,P in s for _ in range(l+sum(x*y for x,y in zip(V,P))))
 def rec(i,V,z):
  if i==d:
   if z==0:
    h,g=word(S,V),word(T,V)
    if h!=g:yield h,g
   return
  for x in range(z//C[i]+1):yield from rec(i+1,V+(x,),z-x*C[i])
 if n>=B:yield from rec(0,(),n-B)
if __name__=='__main__':
 Q=json.load(open('collision-symbolic-bases.json'));P=json.load(open(prev/'rare_collision_patterns.json'))
 for n in map(int,sys.argv[1:]):
  t=time.monotonic();old={(h,g)for p in P for h,g,f,v in make(p,n,oriented=True)};new={pair for h,g in Q for pair in expand(h,g,n)}
  assert old==new,(n,len(old),len(new),len(old-new),len(new-old))
  print(n,len(new),'exact collision orientation pairs',round(time.monotonic()-t,3),flush=True)
