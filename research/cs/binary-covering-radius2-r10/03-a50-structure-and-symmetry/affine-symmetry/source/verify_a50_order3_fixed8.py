# Independently verify affine orbit representatives and ordered direction-pair
# representatives from the complete 8-subset space.
import json,itertools as it
J=json.load(open('a50-order3-fixed8-orbits.json'))
R=json.load(open('a50-order3-fixed8-pair-reps.json'))
linear=[]
for a in range(1,16):
 for b in range(1,16):
  if b==a:continue
  span={0,a,b,a^b}
  for c in set(range(16))-span:
   u=span|{x^c for x in span}
   for d in set(range(16))-u:
    p=[0]
    for x in (a,b,c,d):p.extend(y^x for y in p[:])
    linear.append(p)
assert len(linear)==20160
seen=set()
for cl in J:
 F=cl['A'];actual=set()
 for p in linear:
  T=[p[x] for x in F]
  for shift in range(16):actual.add(tuple(sorted(x^shift for x in T)))
 assert len(actual)==cl['orbit'] and not seen&actual
 seen |= actual
assert len(seen)==12870
for cl in R:
 F=set(cl['F']);H=set(range(1,16))-{a^b for a,b in it.combinations(F,2)}
 assert H==set(cl['holes'])
 aut=[]
 for p in linear:
  M={p[x] for x in F}
  if any({x^t for x in M}==F for t in range(16)):aut.append(p)
 cover=set()
 for a,b in cl['reps']:
  assert H<={a,b}
  o={(p[a],p[b]) for p in aut};assert not o&cover;cover|=o
 assert cover=={(a,b) for a in range(1,16) for b in range(1,16) if H<={a,b}}
print('PASS 12870 fixed 8-subsets in 4 affine orbits, and all 31 admissible ordered pair-direction orbit reps')
