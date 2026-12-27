import collections,json
def read(f):return {tuple(map(int,l.split()[1:])) for l in open(f)}
input_set=read('a50-order3-near-profiles-k3.txt');live=read('a50-order3-near-profiles-parity-live.txt');reps=read('a50-order3-near-profile-reps.txt')
A=json.load(open('a50-order3-seven-holes.json'));B=collections.Counter(a>>4 for a in A);base=tuple(B[i] for i in range(64))
def reduce(x,rows):
 for a,b in rows:
  if x>>a&1:x^=b
 return x
ok=set()
for n in input_set:
 S=[a for a in range(64) if n[a]]
 cap=[0]*64;row=[]
 for a in S:
  cap[0]+=n[a]*(n[a]-1)//2
  for b in S:
   if a<b:cap[a^b]+=n[a]*n[b]
 for q in range(64):
  if cap[q]!=(15 if q==0 else 16):continue
  mask=sum(1<<a for a in S if (n[a^q]%2 if q else n[a]%2==0))
  t=reduce(mask,row)
  if t:
   i=(t&-t).bit_length()-1;row.append((i,t));row.sort()
 c={a:reduce(1<<a,row) for a in S}
 if any(n[a]==2 and c[a]==0 for a in S):continue
 # Directly group forced-equal singleton-pair labels and assess duplicate double-pair products.
 dupl=collections.Counter();single=collections.defaultdict(set)
 for a in S:
  for b in S:
   if a>=b:continue
   q=a^b
   if n[a]==n[b]==1:
    z=c[a]^c[b]
    if z in single[q]:dupl[q]+=1
    single[q].add(z)
   if n[a]==n[b]==2 and c[a]==c[b]:dupl[q]+=2
 if all(v<=cap[q]-16 for q,v in dupl.items()):ok.add(n)
assert ok==live
maps=[tuple(map(int,l.split())) for l in open('a50-order3-base-automorphisms.txt')]
assert len(set(maps))==192
for p in maps:
 assert set(p)==set(range(64)) and p[0]==0
 assert all(p[a^b]==p[a]^p[b] for a in range(64) for b in range(64))
 assert all(base[a]==base[p[a]] for a in range(64))
seen=set()
for n in reps:
 orbit=set()
 for p in maps:
  y=[0]*64
  for i,v in enumerate(n):y[p[i]]=v
  orbit.add(tuple(y))
 assert not orbit&seen
 seen|=orbit
assert seen==live
print('PASS exact independent parity screen 32512 -> 21856, 192 verified linear maps cover precisely 115 disjoint orbits.')
