# Dedup modular survivor matrices by exact weighted graph isomorphism.
from t21_repeat_pair_compat import parse
from collections import Counter,defaultdict
from pathlib import Path
import sys
def graph(l):
 O,T,W,c,Z,G=parse(l);return (O,T,W,c,Z)
def signature(a):
 O,T,W,c,A=a;n=len(c)
 co=[(c[i],sum(x!=0 for x in A[i]),tuple(sorted(x for x in A[i]if x)))for i in range(n)]
 for _ in range(n):
  sig=[(co[i],tuple(sorted((A[i][j],co[j])for j in range(n)if A[i][j])))for i in range(n)]
  mp={k:i for i,k in enumerate(sorted(set(sig)))};nx=[mp[i]for i in sig]
  if nx==co:break
  co=nx
 return O,T,W,tuple(sorted(Counter(co).items())),tuple(sorted(Counter((min(co[i],co[j]),max(co[i],co[j]),A[i][j])for i in range(n)for j in range(i+1,n)if A[i][j]).items()))
def iso(a,b):
 if a[:3]!=b[:3]:return False
 c,A=a[3:];d,B=b[3:];n=len(c)
 cols=[(c[i],sum(x!=0 for x in A[i]),tuple(sorted(x for x in A[i]if x)))for i in range(n)];ds=[(d[i],sum(x!=0 for x in B[i]),tuple(sorted(x for x in B[i]if x)))for i in range(n)]
 for _ in range(n):
  x=[(cols[i],tuple(sorted((A[i][j],cols[j])for j in range(n)if A[i][j])))for i in range(n)]
  y=[(ds[i],tuple(sorted((B[i][j],ds[j])for j in range(n)if B[i][j])))for i in range(n)]
  mp={k:i for i,k in enumerate(sorted(set(x+y)))};nx=[mp[i]for i in x];ny=[mp[i]for i in y]
  if sorted(nx)!=sorted(ny):return False
  if nx==cols and ny==ds:break
  cols,ds=nx,ny
 chosen={};used=set()
 def dfs():
  if len(chosen)==n:return True
  cand=[]
  for i in range(n):
   if i in chosen:continue
   poss=[j for j in range(n)if j not in used and cols[i]==ds[j]and all(A[i][x]==B[j][y]for x,y in chosen.items())]
   if not poss:return False
   cand.append((len(poss),i,poss))
  _,i,P=min(cand)
  for j in P:
   chosen[i]=j;used.add(j)
   if dfs():return True
   chosen.pop(i);used.remove(j)
  return False
 return dfs()
if __name__=='__main__':
 for f in sys.argv[1:]:
  seen=defaultdict(list);n=0;m=0
  for line in Path(f).read_text().splitlines():
   if not line.startswith('MODPASS'):continue
   a=graph(line);s=signature(a);n+=1
   if any(iso(a,b)for b in seen[s]):continue
   seen[s].append(a);m+=1;print(line)
  print(f,n,'->',m,file=sys.stderr)
