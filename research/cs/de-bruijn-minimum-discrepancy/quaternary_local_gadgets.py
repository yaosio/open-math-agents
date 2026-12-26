"""Finite interior normalization gadgets with binary-rich guards on both sides.
Then any nonbinary local replacement is free, so depth is exact local color
change plus baseline residue. This is a finite symbolic-context experiment."""
import itertools,collections,time,json
def val(a):
 d=[(x-y)%4 for x,y in zip(a,a[1:])]
 return (2*d.count(3)-sum(x==y==3 for x,y in zip(d,d[1:])))%4
def gadget(left,orig,right,C):
 base=val(left+orig+right);w=len(orig)
 p={t:3 if all(x<=1 for x in t)else (C+val(left+t+right)-base)%4 for t in itertools.product(range(4),repeat=w)}
 D={orig:0};Q=[orig];P={}
 for t in Q:
  if t>orig and all(x<=1 for x in t)and sum(t)==sum(orig):
   path=[t]
   while t!=orig:t=P[t];path.append(t)
   return path[::-1]
  for j in range(w):
   for e in (1,2,3):
    v=t[:j]+((t[j]+e)%4,)+t[j+1:]
    if v not in D and (p[t]-p[v])%4==e:
     D[v]=D[t]+1;P[v]=t;Q.append(v)
 return None
R={};st=time.perf_counter()
for w in range(2,6):
 good=0;bad=0;fail=[];total=0;mx=0
 for a in itertools.product((0,1),repeat=w+4):
  left,orig,right=a[:2],a[2:2+w],a[2+w:]
  if tuple(sorted(orig,reverse=True))==orig:continue
  for C in range(4):
   total+=1;p=gadget(left,orig,right,C)
   if p is None:bad+=1;fail.append((a,C))
   else:
    good+=1;mx=max(mx,len(p)-1);R[(''.join(map(str,a)),C)]=p
 print(w,good,bad,total,'max path',mx,'sec',round(time.perf_counter()-st,3),'examples',fail[:8],flush=True)
json.dump({f'{k[0]}:{k[1]}':v for k,v in R.items()},open('quaternary-local-gadgets.json','w'))
