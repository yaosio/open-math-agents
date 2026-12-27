from odd_pair_parity import *
import json,collections,functools
A=json.load(open('a50-order3-seven-holes.json'));C=collections.Counter(x^y for i,x in enumerate(A)for y in A[:i]);U={0};basis=[]
for x,m in C.items():
 if m>=4 and x not in U:basis.append(x);U|={x^z for z in U}
assert len(U)==64
I={0:0}
for i,b in enumerate(basis):I.update({x^b:y^(1<<i) for x,y in list(I.items())})
F=collections.defaultdict(list)
for a in A:
 z=min(a^u for u in U);F[z].append(I[a^z])
assert sorted(map(len,F.values()))==[8,8,8,8,8,10]
def rank(v):
 s={}
 for x in v:
  while x:
   p=x.bit_length()-1
   if p in s:x^=s[p]
   else:s[p]=x;break
 return len(s)
for k,B in F.items():
 assert functools.reduce(int.__xor__,B,0)==0
 rows=[sum((sum(((x>>i)&1)*((x>>j)&1) for x in B)%2)<<j for j in range(6)) for i in range(6)]
 if len(B)==8:assert not any(rows);V={x^B[0] for x in B};assert all(x^y in V for x in V for y in V)
 else:assert rank(rows)==6
assert all(C[x]%2 for x in range(1,1024) if x not in U)
assert sum(C[x]%2 for x in U)==27
print('PASS five weight8 zero-moment fibres, weight10 nondegenerate moment rank6, 27 odd internal and 960 odd external differences')
