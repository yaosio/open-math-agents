import re,json,collections
R=json.load(open('a49-19-root8-orbits.json'));L=open('a49-19-root8-spectrum.log').read()
P={};rows=[]
for l in L.splitlines():
 if l.startswith('KEEP '):rows.append(tuple(map(int,l[5:].strip().strip(',').split(','))))
 if l.startswith('PROFILE '):
  s=l.split();i,c=int(s[1]),int(s[3]);C=collections.Counter(R[i])
  N=[n for n in rows if 0 not in R[i] and 4<=n[0]<=7 and all(n[j]<=8-C[j]for j in range(1,16))]
  if N:P[i,c]=N
  rows=[]
assert len(P)==13 and sum(map(len,P.values()))==16
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  V={0,a,b,a^b}
  for c in set(range(16))-V:
   U=V|{x^c for x in V}
   for d in set(range(16))-U:
    G.append(tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^(d if x&8 else 0)for x in range(16)))
def key(A):
 x=0
 for v in sorted(A):x=16*x+v
 return x
D={(key(g[v]for v in R[i])<<4)|g[c]for i,c in P for g in G}
with open('a49-19-shared-plane-allowed.keys','w')as f:
 for x in sorted(D):print(x,file=f)
with open('a49-19-shared-plane.in','w')as f:
 for i in sorted({i for i,c in P}):print(i,*R[i],file=f)
print('keys',len(D),'profiles',len(P),'populations',sum(map(len,P.values())))
