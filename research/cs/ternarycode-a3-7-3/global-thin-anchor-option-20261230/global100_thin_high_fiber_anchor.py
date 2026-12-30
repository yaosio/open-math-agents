"""Optional WLOG high triple-fiber anchor on exact thin model.
Prior unconditional size100 theorem: some three-coordinate fiber has
at least5 words. Choose any5 inside it; length4 d>=3 code has a D3
pair (otherwise max3). Prior complete five-word isometry catalogue has
five reps, each rooted at 0000 with pair1110. Swap axes3/6 to match
current exact lift pair0000111. Real code can be mapped to one of five
reps by ambient Hamming isometry. Select one rep; no assumption on
maximal fiber size. Actual word bits enforce exact distances.
"""
import sys,json,itertools as I
M=json.load(open(sys.argv[1]));X=M['X'];n=M['nv'];A=json.load(open(sys.argv[2]))['reps'];W=list(I.product(range(3),repeat=7));ix={w:i for i,w in enumerate(W)};C=[];sel=[];R=[]
def rot(w):
 q=list(w);q[3],q[6]=q[6],q[3];return tuple(q)
for r in A:
 if r[1]!=5:continue
 U=sorted(rot(w) for w in r[-1]);assert len(U)==5 and (0,)*7 in U and (0,0,0,0,1,1,1) in U
 assert all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in I.combinations(U,2))
 n+=1;sel.append(n);R.append([ix[w] for w in U])
 for w in U:C.append([-n,X[ix[w]]])
assert len(sel)==5;C.append(sel)
with open(sys.argv[3],'w') as f:
 print('p cnf',n,len(C),file=f)
 for c in C:print(*c,0,file=f)
json.dump(dict(nv=n,nc=len(C),reps=R,selectors=sel),open(sys.argv[3]+'.map','w'))
print('five WLOG anchor reps',len(C),'clauses',len(sel),'selectors')
