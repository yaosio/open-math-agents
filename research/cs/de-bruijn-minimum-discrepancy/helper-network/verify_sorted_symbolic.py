from sorted_symbolic_bases import *
def expansions(seg,n):
 B=sum(l for a,l,P in seg);d=len(seg[0][2]);C=[sum(P[i]for a,l,P in seg)for i in range(d)]
 def rec(i,V,z):
  if i==d:
   if z==0:yield tuple(a for a,l,P in seg for _ in range(l+sum(x*y for x,y in zip(V,P))))
   return
  for x in range(z//C[i]+1):
   yield from rec(i+1,V+(x,),z-x*C[i])
 if n>=B:yield from rec(0,(),n-B)
if __name__=='__main__':
 Q=json.load(open('sorted-symbolic-bases.json'));P=patterns()
 for n in map(int,sys.argv[1:]):
  t=time.monotonic();old={h for p in P for h in global_candidates(p,n)};new={h for s in Q for h in expansions(s,n)}
  assert old==new,(n,len(old),len(new),len(old-new),len(new-old))
  print(n,len(new),'exactly equal to old independent sorted catalogue',round(time.monotonic()-t,3),flush=True)
