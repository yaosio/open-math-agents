"""Grow finite gadget basis only on contexts not already reducible.
This searches at most a few hundred contexts of each width, not all words.
"""
import itertools,collections,time,json,sys
src=open('quaternary_local_gadgets.py').read();exec(src[:src.index('R={}')])
R=json.load(open('quaternary-local-gadgets.json'))
st=time.perf_counter()
for width in (6,7,8):
 for C in (2,3,1,0):
  good={k.split(':')[0]for k in R if int(k.split(':')[1])==C}
  contexts=[]
  for a in itertools.product('01',repeat=width+4):
   s=''.join(a)
   if any(g in s for g in good):continue
   b=tuple(map(int,s));orig=b[2:-2]
   if tuple(sorted(orig,reverse=True))==orig:continue
   contexts.append(s)
  print('width',width,'C',C,'irreducible candidate contexts',len(contexts),'sec',round(time.perf_counter()-st,3),flush=True)
  successes=0
  # Only bounded pilot for width8; avoid expensive infinite attempts.
  for s in contexts:
   b=tuple(map(int,s));p=gadget(b[:2],b[2:-2],b[-2:],C)
   if p:R[f'{s}:{C}']=p;successes+=1
   if time.perf_counter()-st>110:break
  print('new gadgets',successes,'of',len(contexts),'sec',round(time.perf_counter()-st,3),flush=True)
  json.dump(R,open('quaternary-local-gadgets-extended.json','w'))
  if time.perf_counter()-st>110:break
 if time.perf_counter()-st>110:break
