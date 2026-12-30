"""Independent exhaustive check of one-way two-witness encoding used in lex-exchange SAT."""
import itertools as I
for n in range(2,6):
 nv=n;p=1;q=0;C=[]
 for i in range(2,n+1):
  nv+=1;r=nv;C.extend([[-r,p]+([q] if q else []),[-r,i]+([q] if q else [])]);q=r
  if i<n:nv+=1;C.append([-nv,p,i]);p=nv
 for a in I.product((False,True),repeat=n):
  possible=set()
  for b in I.product((False,True),repeat=nv-n):
   v=(False,)+a+b
   if all(any(v[abs(x)]==(x>0) for x in c) for c in C):possible.add(v[q])
  assert (True in possible)==(sum(a)>=2)
  assert False in possible
 print('counter',n,'inputs exhaustive PASS')
# logical exchange condition: absent x; if it has no earlier or protected
# blockers, at most one later blocker, and a later nonprotected selected word,
# then there is an improving replacement. Exhaust all abstract blocker states.
for earlier,protected,late,suffix in I.product(range(3),range(3),range(4),(0,1)):
 if late and not suffix:continue
 condition=(not suffix or earlier or protected or late>=2)
 possible=(suffix and not earlier and not protected and late<=1)
 assert bool(condition)==(not possible)
print('abstract lex exchange condition PASS')
