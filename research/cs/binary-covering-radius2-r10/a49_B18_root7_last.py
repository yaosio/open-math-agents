"""Close the final universal root7 shape using exact q16 marginals."""
import itertools,collections,json,re
A=json.load(open('a49-B18-root8-k4-full-orbits.json'))
L=open('a49-B18-root8-k4-universal.log').read()+open('a49-B18-root8-k4-extra.log').read()
P={};rows=[]
for line in L.splitlines():
 if line.startswith('KEEP '):rows.append(tuple(map(int,line[5:].strip(',').split(','))))
 if line.startswith('PROFILE '):
  s=line.split();assert len(rows)==int(s[10]);P[int(s[1])]=rows;rows=[]
a=[1,2,4,8,16]*2+[31]
# For quotient by a basis direction, remaining 4 bits are already in orbit14.
print('profile14',A[14],P[14])
assert collections.Counter(A[14])==collections.Counter([0]+[1,2,4,8]*2+[15])
assert len(P[14])==1
n=P[14][0]
W=[sum((-1)**((u&v).bit_count()%2)*n[v]for v in range(16))for u in range(16)]
S={0:31}
for p in range(5):
 for u in range(32):
  if u>>p&1:continue
  x=(u&((1<<p)-1))|((u>>(p+1))<<p)
  if u in S:assert S[u]==W[x]
  S[u]=W[x]
print('fixed spectrum',sorted(S.items()))
assert set(S)==set(range(31))
lim=13-abs(18-2*sum((31&v).bit_count()%2 for v in a))
valid=0
for y in range(-13,12,4):
 if abs(y)>lim:continue
 X=[sum((-1)**((u&v).bit_count()%2)*(S[u]if u!=31 else y)for u in range(32))for v in range(32)]
 ok=all(x>=0 and x%32==0 for x in X)
 print('remaining coefficient',y,'inverse min',min(X),'residues',sorted({x%32 for x in X}),'integral',ok)
 if not ok:continue
 T=[x//32 for x in X];C=collections.Counter(a);C[0]+=7
 if all(sum(C[j]*T[i^j]for j in C)>=16 for i in range(32)):valid+=1;print('KEEP',T)
assert valid==0
print('PASS final shape')
