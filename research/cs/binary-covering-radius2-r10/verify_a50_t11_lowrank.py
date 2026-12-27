from itertools import product
O={}
for k in range(6):
 for g in range(2):
  O[k,g]=tuple(sorted(set((w*w-2*(11-2*k)**2-46)//2 for w in range(0,17,2) if w%4==(0 if g else 2) and abs((w*w-2*(11-2*k)**2-46)//2)<=82)))
# The only codimension-two constant-character spectra: -46,-16,-16 with gamma (0,1).
admiss=[]
for r in product(*[tuple((a,g) for g in range(2) for a in O[0,g]) for _ in range(3)]):
 if r[2][1]!=r[0][1]^r[1][1]:continue
 v=(82,)+tuple(a for a,g in r)
 h=[sum(a*(1-2*((i&j).bit_count()%2)) for j,a in enumerate(v)) for i in range(4)]
 if all(x>=0 and x%4==0 for x in h):admiss.append(r)
assert len(admiss)==3 and all(sorted(a for a,g in r)==[-46,-16,-16] for r in admiss)
for k in (1,3):
 for g in (0,1):
  n=0
  for u in product(O[k,g],O[k,g],O[k,g^1],O[k,g^1]):
   n+=1;x=[sum(a*(1-2*((i&j).bit_count()%2)) for j,a in enumerate(u)) for i in range(4)]
   assert any(z%4 or abs(z//4)>m or (z//4-m)%2 for z,m in zip(x,[1,32,17,32]))
  print('PASS rank7 forbidden eval',k,g,n)
# rank8 h split5/77; choose lift gamma0.
for k in (1,2):
 a=[((s+t)//2,(s-t)//2) for s,t in product(O[k,0],O[k,1]) if (s+t-10)%4==0 and (s-t-154)%4==0 and abs(s+t)<=10 and abs(s-t)<=154]
 assert a==([] if k==1 else [(1,-55)])
print('PASS rank8 5/77 spectrum: no coloops, pair triangle impossible (77-3*55<0)')
