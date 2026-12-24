"""Use the exact disk oracle to stress-test runner-up openings.
Only a lower-bound improvement above 13 rejects the opening at
budget 28; a pass is not a 28-comparison algorithm."""
import time,collections
from itertools import combinations
from projection_bound import add,below,bits,induced,reduce,static,simple_lower,matching_cost,TABLE
from disk_oracle import Oracle
def runner(chain=False):
 P=(0,)*16
 for i in range(4):
  w,b,r,d=4*i,4*i+1,4*i+2,4*i+3
  for x,y in [(w,b),(w,r),(r,d)]:P=add(P,x,y)
 for x,y in ([(2,6),(6,10),(10,14)] if chain else [(2,6),(2,10),(10,14)]):P=add(P,x,y)
 return P
def probe(P,k,M,O):
 P,k=reduce(P,k)
 n=len(P);full=(1<<n)-1;B=below(P);best=simple_lower(P,k);witness=None;cnt=collections.Counter()
 print('start',n,k,'static',static(P,k),'simple',best,flush=True)
 for m in range(1,min(M,n-1)+1):
  for rem in combinations(range(n),m):
   mask=sum(1<<x for x in rem);S=full^mask
   for part in range(1<<m):
    D=sum(1<<x for j,x in enumerate(rem) if part>>j&1);U=mask^D
    k2=k-D.bit_count()
    if not 1<=k2<=S.bit_count():continue
    if any(B[x]&~D for x in bits(D)) or any(P[x]&~U for x in bits(U)):continue
    cost=sum(not(P[x]&(D|S)) for x in bits(D))+sum(not(B[x]&(S|U)) for x in bits(U))
    Q=induced(P,S)
    nQ,kQ=reduce(Q,k2)
    if len(nQ)<=12:
     cnt['queries']+=1;v=O.get(Q,k2)
    else:v=None
    if v is None:
     c=matching_cost(Q)
     if c is None:continue
     v=TABLE[len(Q)][min(k2,len(Q)+1-k2)-1]-c
    else:cnt['hits']+=1
    if cost+v>best:
     best=cost+v;witness=(D,U,Q,k2,cost,v)
     print('improved',best,'witness',witness,flush=True)
  print('removed',m,'counts',dict(cnt),'best',best,flush=True)
 return best,witness
if __name__=='__main__':
 O=Oracle('corpus.sqlite')
 for chain in (False,True):
  print('runnerup chain' if chain else 'Cremer R16',flush=True)
  t=time.time();print('Result',probe(runner(chain),8,5,O),'seconds',round(time.time()-t,2),flush=True)
