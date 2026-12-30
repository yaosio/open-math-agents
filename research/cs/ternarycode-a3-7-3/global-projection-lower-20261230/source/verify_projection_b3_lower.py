from itertools import product
from math import comb
from functools import lru_cache
P=list(product(range(3),repeat=3));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
reps=[(),((0,0,0),),((0,0,0),(0,1,1)),((0,0,0),(1,1,1)),((0,0,0),(0,1,1),(1,0,1)),((0,0,0),(0,1,1),(0,2,2))]
@lru_cache(None)
def minimize(caps,n):
 if not caps:return 0 if n==0 else 10**8
 if n<0 or n>sum(caps):return 10**8
 c=caps[0]
 return min(comb(t,2)+minimize(caps[1:],n-t) for t in range(min(c,n)+1))
tested=0;minslack=10**9
for H in reps:
 h=len(H);U=[p for p in P if all(D(p,q)>=2 for q in H)];O=[p for p in P if p not in H+tuple(U)]
 J=[[j for j,q in enumerate(H) if D(p,q)==1] for p in O]
 for e in product(range(3),repeat=h):
  ee=sum(e)
  if h==3 and len(U)==11 and ee:continue
  if h==3 and len(U)==12 and ee>1:continue
  heavy=[7+x for x in e];caps=tuple(sorted([6]*len(U)+[2-max(e[j] for j in a) for a in J]))
  n=100-sum(heavy)
  actual=sum(comb(x,2) for x in heavy)+minimize(caps,n)
  if actual>=10**8:continue
  lower=138+13*(h>=1)+15*(h>=2)+9*(h>=3)+sum((21,15,32,23)[:ee])+6*(h==2 and len(U)==13)+3*(h==3 and len(U)==11)+13*(h==1 and ee==2)
  assert actual>=lower,(H,e,actual,lower)
  tested+=1;minslack=min(minslack,actual-lower)
  print('case',h,len(U),e,'exact',actual,'encoded lower',lower)
print('verified',tested,'feasible scenarios', 'min slack',minslack)
