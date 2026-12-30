"""Independent checker and exact SAT encoding of pooled deficit cuts.
For size100 selection, cover inequalities sum to cost, hence total
positive deficiency on selected points >=100*scale-cost. Also encode
its implied minimum number of deficit vertices selected."""
import sys,json,itertools as I
from cnf_counter import CNF
from binary_count import full,xor2,and2,ge
W=list(I.product(range(3),repeat=7));N=len(W)
base,mp,jfile,out=sys.argv[1:5];X={int(w):v for w,v in json.load(open(mp))['X'].items()}
_,_,nv,nc=open(base).readline().split();nv=int(nv);C=CNF(nv)
def wsum(terms):
 B=[[]]
 for x,w in terms:
  assert w>=0;i=0
  while w:
   if i>=len(B):B.append([])
   if w&1:B[i].append(x)
   w>>=1;i+=1
 i=0
 while i<len(B):
  while len(B[i])>2:
   a,b,c=B[i][-3:];B[i][-3:]=[];s,z=full(C,a,b,c);B[i].append(s)
   if i+1==len(B):B.append([])
   B[i+1].append(z)
  i+=1
 out=[];carry=None
 for row in B:
  rr=list(row)+([carry] if carry is not None else [])
  if len(rr)==3:s,carry=full(C,*rr)
  elif len(rr)==2:s=xor2(C,*rr);carry=and2(C,*rr)
  elif len(rr)==1:s=rr[0];carry=None
  else:s=-C.true;carry=None
  out.append(s)
 if carry is not None:out.append(carry)
 return out
for q in json.load(open(jfile)):
 V=q['words'];assert set(V)==set(X) and len(set(V))==len(V)
 scale=q['scale'];assert type(scale)==int and scale>0
 c=[0]*N;cost=0
 for R,v in q['dual']:
  assert type(v)==int and v>=0 and len(set(R))==len(R) and all(0<=w<N for w in R)
  assert all(sum(x!=y for x,y in zip(W[a],W[b]))<=2 for a,b in I.combinations(R,2))
  for w in R:c[w]+=v
  cost+=v
 assert cost==q['upper'] and cost<100*scale
 d=[(w,scale-c[w]) for w in V if c[w]<scale]
 assert [list(x) for x in d]==q['deficit'];gap=100*scale-cost;assert gap==q['gap']
 k=0;t=0
 for v in sorted([z for w,z in d],reverse=True):
  if t>=gap:break
  t+=v;k+=1
 if t<gap:C.add(-C.true)
 else:
  assert k==q['required'];C.add(C.count([X[w] for w,v in d],k))
  ge(C,wsum([(X[w],v) for w,v in d]),gap)
 print('verified weighted pool cut D',len(d),'required',k,'gap',gap)
C.dump(out);print('delta',C.n-nv,'vars',len(C.C),'clauses')
