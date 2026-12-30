"""Strict seed coverage and literal verification for required 4-shape q3 catalog.
First chunk unrestricted; two chunks use recorded exact 20-seed prefix;
other chunks complete. All rows checked, then select necessary 4 shapes."""
import pathlib,sys,itertools,json,collections,hashlib
base=pathlib.Path(sys.argv[1]);root=pathlib.Path(sys.argv[2]);out=pathlib.Path(sys.argv[3])
U=(base/'uniform12.txt').read_text().splitlines();assert len(U)==122 and len(set(U))==122
D=json.load(open(sys.argv[4]));S9={tuple(z) for r in D for i,z in r[3]}
D4=json.load(open(sys.argv[5]));S4={tuple(z) for r in D4 for i,z in r[3]};assert len(S9)==9 and len(S4)==4 and S4<=S9
assert all(sum(tuple(z) in S4 for i,z in r[3])>=2 for r in D)
W=list(itertools.product(range(3),repeat=6))
def col(vals):
 d={};s=0
 for x in vals:s=5*s+(0 if x is None else d.setdefault(x,len(d)+1))
 return s
def shape(rows):
 return min(tuple(sorted([0]+[col([r.get(h) for r in p]) for h in range(6)])) for p in itertools.permutations(rows))
# a,b, raw prefix, log prefix, input slice endpoint (parent chunk),
# shape scope (unrestricted/9/4).
chunks=[(1,20,'a373-three-excess34-1-20','a373-three-excess34-overlap',122,0),(21,40,'a373-three-excess34-21-40-required','a373-three-excess34-21-50-required',50,9),(41,50,'a373-three-excess34-41-50-selected4','a373-three-excess34-41-50-selected4',50,4),(51,70,'a373-three-excess34-51-70-required','a373-three-excess34-51-80-required',80,9),(71,80,'a373-three-excess34-71-80-selected4','a373-three-excess34-71-80-selected4',80,4),(81,102,'a373-three-excess34-81-102-required','a373-three-excess34-81-102-required',102,9),(103,122,'a373-three-excess34-103-122-required','a373-three-excess34-103-122-required',122,9)]
assert [i for a,b,*_ in chunks for i in range(a,b+1)]==list(range(1,123))
totalraw=totalhit=partials=0
with out.open('w') as f:
 for a,b,raw,log,parent,scope in chunks:
  if a!=1:assert (root/f'a373-three-uniform12-{a}-{parent}.txt').read_text().splitlines()==U[a-1:parent]
  loglines=(root/(log+'.log')).read_text().splitlines()
  expected=str(b-a+1);rows=[l.split() for l in loglines if l.split() and l.split()[0]==expected]
  assert rows,(a,b,'not completed')
  _,p,n,sec=rows[-1];p,n=int(p),int(n);partials+=p
  rawfile=root/(raw+'-raw.txt');n0=hit=0
  for l in rawfile.open():
   A=[W[int(x)] for x in l.split()];assert len(A)==len(set(A))==34
   assert min(sum(x!=y for x,y in zip(v,w)) for v,w in itertools.combinations(A,2))>=3
   marks=[]
   for i,j in itertools.combinations(range(6),2):
    C=collections.Counter((x[i],x[j]) for x in A);assert len(C)==9 and min(C.values())>=3 and max(C.values())<=5
    marks.extend({i:x,j:y} for (x,y),v in C.items() if v==5)
   assert len(marks)==3
   z=shape(marks)
   if scope==9:assert z in S9
   if scope==4:assert z in S4
   if z in S4:f.write(l.strip()+'\n');hit+=1
   n0+=1
  assert n==n0,(a,b,n,n0);totalraw+=n0;totalhit+=hit
  print(a,b,'scope',scope,'tested partials',p,'raw',n0,'selected4',hit,hashlib.sha256(rawfile.read_bytes()).hexdigest(),flush=True)
print('COMPLETE 122 seeds',partials,'partials',totalraw,'literal rows',totalhit,'selected4')
