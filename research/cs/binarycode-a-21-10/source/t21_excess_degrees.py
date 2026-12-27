def seq(n,s,maxd=20):
 if n==0:
  if s==0:yield ()
  return
 for d in range(min(s,maxd),max(0,(s+n-1)//n)-1,-1):
  for tail in seq(n-1,s-d,d):yield (d,)+tail
def graphic(d):
 x=list(d)
 while x:
  x.sort(reverse=True);a=x.pop(0)
  if a>len(x):return False
  for i in range(a):
   x[i]-=1
   if x[i]<0:return False
 return True
for T in range(10,22):
 o=T if T%2==0 else 21-T
 d=[x for x in seq(21,2*T,min(20,T)) if sum(v%2 for v in x)==o and sum(v*v for v in x)>=T*(21-T) and graphic(x)]
 print(T,len(d), 'active', min((sum(v>0 for v in x) for x in d),default=0),max((sum(v>0 for v in x) for x in d),default=0), 'max degree', min((max(x)for x in d),default=0),max((max(x)for x in d),default=0))
