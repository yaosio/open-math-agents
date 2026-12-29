"""Exact maximal union filter using bit-parallel inverted incidence.
Parent sets compressed to the actual word union. A candidate is dominated
iff intersection of maximal-union incidence bitmaps for ALL of its words
is nonempty. This replaces scanning hundreds of candidate supersets."""
import json,itertools,time,sys
from pathlib import Path
A=json.load(open('/tmp/a373-recombined-99-codes.json'))[:int(sys.argv[1])]
threshold=int(sys.argv[2]);universe=sorted(set().union(*map(set,A)));ix={a:i for i,a in enumerate(universe)}
P=[sum(1<<ix[w] for w in a) for a in A]
d={}
for i,j in itertools.combinations(range(len(P)),2):
 U=P[i]|P[j];n=U.bit_count()
 if 99<n<=198-threshold:d.setdefault(U,(i,j))
lst=sorted(d,key=int.bit_count,reverse=True);idx=[0]*len(universe);freq=[0]*len(universe);M=[];coverage=[];t=time.monotonic()
# Do not index same-size unions until their entire group is done.
for n,group in itertools.groupby(lst,key=int.bit_count):
 new=[]
 for U in group:
  q=U;words=[];rare=None
  while q:
   b=q&-q;q-=b;w=b.bit_length()-1;words.append(w)
   if rare is None or freq[w]<freq[rare]:rare=w
  a=idx[rare]
  for w in words:
   if not a:break
   a&=idx[w]
  if a:
   j=(a&-a).bit_length()-1;assert U&M[j]==U
  else:
   j=len(M);M.append(U);new.append((j,words))
  coverage.append((d[U],j))
 for j,words in new:
  b=1<<j
  for w in words:idx[w]|=b;freq[w]+=1
print('eligible distinct unions',len(lst),'maximal',len(M),'dominated',len(lst)-len(M),'elapsed',time.monotonic()-t)
out=Path(f'/tmp/a373-maximal-pair-unions-fast-{len(P)}-{threshold}.json');json.dump(dict(maximal=[d[u] for u in M],coverage=coverage),out.open('w'))
