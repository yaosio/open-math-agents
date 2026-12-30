"""Lift verified all-five-varying projection cores found after all local
slices were individually satisfiable. Transfer actual isometric images
to all21 exact five-projection occupancy maps."""
import sys,json,itertools as I
from cnf_counter import CNF
m=json.load(open(sys.argv[1]));d=json.load(open(sys.argv[2]));C=CNF(d['nv']);O={(tuple(T),tuple(y)):u for T,y,u in m['occ']};F=list(I.product(range(3),repeat=5));ix={w:i for i,w in enumerate(F)}
N={}
for l in open('/tmp/a373-parent-five-crossslice-selected-normalized.txt'):
 i,k,*v=map(int,l.split());assert len(v)==k and v[0]==0;N[i]=v
A=set()
for l in open('/tmp/a373-parent-five-crossslice-orbit-matches.txt'):
 p,t,x,j=map(int,l.split());z=tuple(sorted(ix[tuple((a+b)%3 for a,b in zip(F[x],F[w]))] for w in N[j]));assert x in z and len(z)==len(set(z));A.add(z)
print('distinct all-five-varying global core masks',len(A))
for T in I.combinations(range(7),5):
 U=[O[T,w][0] for w in F]
 for a in sorted(A):C.add(*[-U[i] for i in a])
C.dump(sys.argv[3]);json.dump(dict(nv=C.n,nc=len(C.C)),open(sys.argv[3]+'.meta','w'));json.dump(sorted(A),open(sys.argv[3]+'.masks.json','w'))
print('crossslice clauses',len(C.C)-1)
