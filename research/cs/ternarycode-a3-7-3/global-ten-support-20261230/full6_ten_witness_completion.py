"""Constructive diagnostic: attempt to complete each first optimistic
10-high component gluing witness into a genuine size100 ternary code.
Failure only excludes that fixed placement, not the geometry.
"""
import json,sys,itertools as I,subprocess,pathlib,time
from cnf_counter import CNF
from binary_count import binsum,exact,ge,le
P=list(I.product(range(3),repeat=3));Q=list(I.product(range(3),repeat=4));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
B=[sum(1<<j for j,y in enumerate(Q) if D(x,y)>=2) for x in Q];F=(1<<81)-1
def bits(m):
 while m:b=m&-m;m-=b;yield b.bit_length()-1
data=json.load(open(sys.argv[1]));where=pathlib.Path(sys.argv[2]);where.mkdir(exist_ok=True);exe=sys.argv[3];cases=[]
for r in data:
 if r['status']!='PASS_RELAXATION':continue
 fixed={p:r['placement'][str(i)][j%3] for i,C in enumerate([C for C in r['components'] if len(C)>1]) for j,p in enumerate(C)}
 base=[P[p]+Q[q] for p,m in fixed.items() for q in bits(m)]
 assert all(D(a,b)>=3 for a,b in I.combinations(base,2))
 V=[]
 for p in range(27):
  if p in fixed:continue
  m=F
  for q,s in fixed.items():
   d=D(P[p],P[q])
   if d==1:
    for x in bits(s):m&=B[x]
   elif d==2:m&=~s
  V.extend(P[p]+Q[x] for x in bits(m))
 cases.append((len(V),r['mask'],fixed,base,V))
cases.sort();out=[]
for n,mask,fixed,base,V in cases:
 C=CNF(n);target=100-len(base)
 for i,j in I.combinations(range(n),2):
  if D(V[i],V[j])<3:C.add(-i-1,-j-1)
 exact(C,binsum(C,list(range(1,n+1))),target)
 singles=[p for p in range(27) if mask>>p&1 and p not in fixed]
 for p in range(27):
  if p in fixed:continue
  L=[i+1 for i,w in enumerate(V) if w[:3]==P[p]];C.atmost(L,8 if p in singles else 5)
  if p in singles:C.add(C.count(L,6))
 # Published single coordinate bounds, exactly including fixed words.
 for j in range(7):
  for a in range(3):
   b=sum(w[j]==a for w in base);u=[i+1 for i,w in enumerate(V) if w[j]==a]
   z=binsum(C,u)
   if b>38 or b+len(u)<26:C.add()
   else:
    if b<26:ge(C,z,26-b)
    le(C,z,38-b)
 f=where/f'{mask}.cnf';C.dump(f);t=time.monotonic()
 r=subprocess.run([exe,'--quiet','-t','5',str(f)],capture_output=True,text=True)
 print('mask',mask,'fixed',len(base),'candidates',n,'target',target,'status',r.returncode,'sec',round(time.monotonic()-t,3),flush=True)
 out.append(dict(mask=mask,fixed=len(base),candidates=n,target=target,status=r.returncode))
 if r.returncode==10:
  v={int(x) for line in r.stdout.splitlines() if line.startswith('v ') for x in line.split()[1:] if int(x)>0}
  W=base+[w for i,w in enumerate(V,1) if i in v]
  assert len(W)==100 and len(set(W))==100 and all(D(a,b)>=3 for a,b in I.combinations(W,2))
  json.dump(W,open('/tmp/a373-full6-ten-completion-answer.json','w'))
  print('FOUND VERIFIED CODE',flush=True);break
 f.unlink(missing_ok=True)
json.dump(out,open(where/'manifest.json','w'),indent=1)
