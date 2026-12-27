# Reuse T10 exact ten-row obstruction on active or inactive subset.
from t21_repeat_pair_compat import parse
from itertools import product
from pathlib import Path
import sys
def solve(line):
 O,T,W,c,Z,G=parse(line);E=21-O
 H=[(22-c[i]-(O if i<O else E))//2+sum(Z[i][j]*(1 if (i<O)==(j<O) else -1)for j in range(21))for i in range(21)]
 M=[[21-c[i] if i==j else -1+2*Z[i][j] if (i<O)==(j<O) else -2*Z[i][j] for j in range(21)]for i in range(21)]
 opts=[[a for a in range(ci+1)if (T-a-h)%2==0 and abs(h)<=T-a]for ci,h in zip(c,H)]
 def star(a,h):
  if sum(a)!=10 or max(a)>1:return False
  return all(abs(x)==1 for x,b in zip(h,a)if b)and sorted(abs(x)for x,b in zip(h,a)if not b)==[0]*10+[10]
 n=0
 for a in product(*opts):
  if sum(a)!=T or sum((ci-2*x)*(ci-2*x+1)for ci,x in zip(c,a))!=W:continue
  n+=1
  if star(a,H):continue
  if T==11 and any(c[j]==0 and abs(H[j])==T and star([ci-x for ci,x in zip(c,a)],[H[i]-(1 if H[j]>0 else -1)*M[i][j]for i in range(21)])for j in range(21)):continue
  return ('star subset not forced',n)
 return ('star obstruction all active assignments',n)
if __name__=='__main__':
 for f in sys.argv[1:]:
  for l in Path(f).read_text().splitlines():
   if not l.startswith('MODPASS')or not l.endswith('survives'):continue
   x=l.rsplit(' ',1)[0];print(x,solve(x),flush=True)
