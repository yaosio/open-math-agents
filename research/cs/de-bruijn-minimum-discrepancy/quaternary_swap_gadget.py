"""Try to normalize a binary forced orbit via fixed-size local gadgets.
Adjacent binary swaps preserve sum of digits, so can lift to valid color path."""
import sys,itertools,collections
source=open('quaternary_color.py').read();exec(source[:source.index('Ds=[data')])
for n in map(int,sys.argv[1:] or ['4','5','6','7','8','9']):
 O,core,feat,forced,ed,rootedge=data(n);oid={s:i for i,q in enumerate(O)for s in q}
 w=np.array([0,0,2,0,0,0,0,0,0,0,0,0,0,3]);c=(feat@w)%4;c[forced]=3
 # all binary reps ending zero, except pure and special core.
 freq=collections.Counter();bad=[]
 for tail in itertools.product((0,1),repeat=n-1):
  if not any(tail):continue
  a=list(tail)+[0];base=sum(x*4**(n-1-i) for i,x in enumerate(a))
  for j in range(n-2):
   if a[j]==a[j+1]:continue
   if oid[base]in core:continue
   target=base+(a[j+1]-a[j])*4**(n-1-j)+(a[j]-a[j+1])*4**(n-2-j)
   if oid[target] in core:continue
   # allow changing only the two exchanged adjacent digits
   vals={}
   for x,y in itertools.product(range(4),repeat=2):
    s=base+(x-a[j])*4**(n-1-j)+(y-a[j+1])*4**(n-2-j);vals[x,y]=c[oid[s]]
   src=(a[j],a[j+1]);dst=src[::-1];dist={src:0};q=[src]
   for x,y in q:
    for e in (1,2,3):
     for t in [((x+e)%4,y),(x,(y+e)%4)]:
      if t not in dist and (vals[x,y]-vals[t])%4==e:
       dist[t]=dist[x,y]+1;q.append(t)
   freq[dist.get(dst,-1)]+=1
   if dst not in dist:bad.append((a,j))
 print(n,freq,'bad examples',bad[:4],flush=True)
