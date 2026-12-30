"""Install exact unconditional projected obstructions independently matched
during parent-extension screen in every available five-coordinate projection.
Small-mask IDs from the independently reverified prior atlas; 19 masks
are isometric images of two DRAT-verified inclusion-minimal cores.
"""
import sys,json,itertools as I
from cnf_counter import CNF
m=json.load(open(sys.argv[1]));d=json.load(open(sys.argv[2]));C=CNF(d['nv'])
O={(tuple(T),tuple(y)):u for T,y,u in m['occ']};S=list(I.combinations(range(7),5));F=list(I.product(range(3),repeat=5));Ix={w:i for i,w in enumerate(F)}
# Complete the remaining five-projection OR bits, using original X word literals.
from collections import defaultdict
W=list(I.product(range(3),repeat=7))
for T in S:
 if (T,F[0]) in O:continue
 Q=defaultdict(list)
 for i,w in enumerate(W,1):Q[tuple(w[j] for j in T)].append(i)
 for y,q in Q.items():
  z=C.var();C.add(-z,*q)
  for x in q:C.add(-x,z)
  O[T,y]=[z]
print('added five-projection variables',C.n-d['nv'],flush=True)
ids={int(l.split()[3]) for l in open('/tmp/a373-parent-five-atlas-matches.txt')};small=set();off=0
for k in (6,7,8,9):
 q=json.load(open(f'/tmp/a373-connected-atlas-k{k}-cuts.json'))
 for i in ids:
  if off<=i<off+len(q):small.add(tuple(q[i-off]))
 off+=len(q);del q
assert len(small)==3990,(len(small),len(ids))
norm=[tuple(map(int,l.split())) for l in open('/tmp/a373-parent-five-core19-normalized.txt')];assert len(norm)==54720
large=set()
for l in open('/tmp/a373-parent-five-core19-matches.txt'):
 p,t,x,i=map(int,l.split());A=tuple(sorted(Ix[tuple((a+b)%3 for a,b in zip(F[x],F[w]))] for w in norm[i]))
 assert len(A)==19 and x in A;large.add(A)
print('matched unique small',len(small),'large',len(large),'known five projections',len(S),flush=True)
for T in S:
 U=[O[tuple(T),y][0] for y in F]
 for A in sorted(small|large):C.add(*[-U[i] for i in A])
print('reuse atlas clauses',len(C.C)-1,flush=True)
C.dump(sys.argv[3]);json.dump(dict(nv=C.n,nc=len(C.C),cover5=S,occ=[[T,y,u] for (T,y),u in O.items()]),open(sys.argv[3]+'.meta','w'))
json.dump(dict(small=sorted(small),large=sorted(large)),open(sys.argv[3]+'.masks.json','w'))
