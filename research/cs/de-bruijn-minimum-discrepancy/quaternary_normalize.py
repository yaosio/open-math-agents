"""Search bounded local gadgets that reduce a forced binary representative
towards lexicographically maximal arrangement at fixed weight."""
import collections,itertools,sys
src=open('quaternary_color.py').read();exec(src[:src.index('Ds=[data')])
for n in map(int,sys.argv[1:] or ['5','6','7','8','9']):
 O,core,feat,forced,ed,rootedge=data(n);oid={s:i for i,q in enumerate(O)for s in q}
 w=np.array([0,0,2,0,0,0,0,0,0,0,0,0,0,3]);c=(feat@w)%4;c[forced]=3
 stats=collections.Counter();bad=[]
 for tail in itertools.product((0,1),repeat=n-1):
  if not any(tail):continue
  if tuple(sorted(tail,reverse=True))==tail:continue
  a=list(tail)+[0];base=sum(x*4**(n-1-i) for i,x in enumerate(a))
  if oid[base] in core:continue
  ok=False
  for width in (2,3,4,5):
   if width>n-1:continue
   for j in range(n-width):
    orig=tuple(a[j:j+width])
    if tuple(sorted(orig,reverse=True))==orig:continue
    pow4=[4**(n-1-j-z)for z in range(width)]
    anchor=base-sum(x*w for x,w in zip(orig,pow4))
    local={t:c[oid[anchor+sum(x*w for x,w in zip(t,pow4))]]for t in itertools.product(range(4),repeat=width)}
    dist={orig:0};Q=[orig]
    for t in Q:
     if t>orig and all(x<=1 for x in t) and sum(t)==sum(orig):
      ok=True;stats[(width,dist[t])]+=1;break
     for z in range(width):
      for e in (1,2,3):
       q=t[:z]+((t[z]+e)%4,)+t[z+1:]
       if q not in dist and (local[t]-local[q])%4==e:
        dist[q]=dist[t]+1;Q.append(q)
    if ok:break
   if ok:break
  if not ok:bad.append(tail);stats['bad']+=1
 print(n,stats,'bad',bad[:4],flush=True)
