"""Extract a small rigorously specified reference-color pair-CSP obstruction.
Solver unsat core is a diagnostic until reduced and independently verified.
"""
import re,ast,sys,itertools,time,json
import z3 as Z
from reference_color_cover import comparable,longest_chain,interval,admissible

file=sys.argv[1];text=open(file).read();m=re.search(r'RANK-TEST SURVIVOR actual traces (\d+) (\d+) (\[[0-9, ]+\])',text)
n,k=map(int,m.groups()[:2]);M=0
for a in ast.literal_eval(m.group(3)):M|=a
U={(x,y) for y in range(n) for x in range(n) if not M>>(y*n+x)&1};p=n-2-k
start=time.monotonic();A=longest_chain(U,n);q=len(A)
V=sorted(U);I={v:i for i,v in enumerate(V)};C=[Z.Int(f'c{i}') for i in range(len(V))]
a=[Z.Bool(f'active{i}') for i in range(len(V))];S=Z.Solver()
for i,v in enumerate(V):
    dom=interval([j for j,w in enumerate(A) if not comparable(v,w)])
    D=[]
    if dom:D.append(Z.And(C[i]>=dom[0],C[i]<=dom[1]))
    if q<p:D.append(Z.And(C[i]>=q,C[i]<p))
    S.add(Z.Implies(a[i],Z.Or(*D)))
for j,v in enumerate(A):S.add(a[I[v]],C[I[v]]==j)
for i,j in itertools.combinations(range(len(V)),2):
    v,w=V[i],V[j]
    if comparable(v,w):
        S.add(Z.Implies(Z.And(a[i],a[j]),C[i]!=C[j]));continue
    dom=interval([l for l,z in enumerate(A) if admissible((v,w,z))]);D=[]
    if dom:D.append(Z.And(C[i]>=dom[0],C[i]<=dom[1]))
    if q<p:D.append(C[i]>=q)
    S.add(Z.Implies(Z.And(a[i],a[j],C[i]==C[j]),Z.Or(*D)))
S.set(timeout=60000)
r=S.check(*a)
print('core check',r,'seconds',round(time.monotonic()-start,2),flush=True)
if r!=Z.unsat:sys.exit()
core=list(S.unsat_core())
print('initial core',len(core),flush=True)
# Delete all redundant assumptions; if solver timeout, keep that one.
for x in core[:]:
    T=[v for v in core if v is not x]
    r=S.check(*T)
    if r==Z.unsat:core=list(S.unsat_core())
print('minimal-ish core',len(core),'seconds',round(time.monotonic()-start,2),flush=True)
pts=[V[int(str(x).split('active')[1])] for x in core]
print('anchors',A)
print('core points',pts)
json.dump({'n':n,'p':p,'anchors':A,'core':pts},open('reference-pair-core.json','w'))
