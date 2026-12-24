"""Audit that two hypothesis generators cover the same raw moves and select
isomorphic outcomes. This is not a lower-bound proof checker."""
import json,sys
from forward_lower import same
from projection_bound import add
from disk_oracle import normalize
parent,a_path,b_path=sys.argv[1:4];n,k,b,*P=map(int,open(parent).read().split());P=tuple(P)
def mapping(path):
 d=json.load(open(path));M={}
 for z,refs in d['chosen'].items():
  r=d['children'][int(z)]
  for x,y,o in refs:
   Q,j=normalize(add(P,x,y)if o==0 else add(P,y,x),k)
   assert r['b']==b-1 and same(tuple(r['P']),r['k'],Q,j)
   M[x,y]=(tuple(r['P']),r['k'])
 return M
A,B=mapping(a_path),mapping(b_path);assert set(A)==set(B)
equal=sum(same(A[p][0],A[p][1],B[p][0],B[p][1])for p in A)
print(parent,'exact mapping coverage',len(A),'equivalent selected outcomes',equal,'of',len(A));assert equal==len(A)
