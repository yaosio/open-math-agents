"""Independent direct bitset enumeration of the best block partition for each anchor case."""
from itertools import product
from pathlib import Path
import json,time,math
F=list(product(range(3),repeat=4));D=[[sum(a!=b for a,b in zip(x,y)) for y in F] for x in F]
adj=[sum(1<<j for j,d in enumerate(row) if d>=3) for row in D]
planes=[[sum(1<<i for i,w in enumerate(F) if w[j]==v) for v in range(3)] for j in range(4)]
A={'A':['0000000','1110000','1201000','2100100'],'B':['0000000','1210000','2120000','1101000']}
for tag in ('A2','A3','B3'):
 cap=int(tag[1]);anchors=[tuple(map(int,w)) for w in A[tag[0]]];J=json.load(open('/tmp/a373-four-anchor-block-'+tag+'.json'));bound,mask=J['bounds'][0];p=[j for j in range(7) if mask>>j&1];s=[j for j in range(7) if not(mask>>j&1)]
 ref={int(a[1]):list(map(int,a[2:])) for l in open('/tmp/a373-four-anchor-block-'+tag+'.txt') if int((a:=l.split())[0])==mask}
 cache={};P=[1];start=time.monotonic()
 for k,v in enumerate(product(range(3),repeat=3)):
  q=0;fix=0
  for i,x in enumerate(F):
   w=[0]*7
   for j,ss in zip(p,x):w[j]=ss
   for j,ss in zip(s,v):w[j]=ss
   if tuple(w) in anchors:fix|=1<<i
   elif all(sum(a!=b for a,b in zip(w,c))>=3 for c in anchors):q|=1<<i
  key=(q,fix)
  if key not in cache:
   H=[0]*10
   def dfs(Q,R,k):
    H[k]+=1
    if k==3*cap:return
    while R:
     b=R&-R;R-=b;i=b.bit_length()-1
     if any((Q&planes[j][F[i][j]]).bit_count()>=cap for j in range(4)):continue
     dfs(Q|b,R&adj[i],k+1)
   if all((fix&m).bit_count()<=cap for row in planes for m in row):dfs(fix,q,fix.bit_count())
   cache[key]=H
  H=cache[key];assert H==ref[k],(tag,k,H,ref[k]);R=[0]*(len(P)+len(H)-1)
  for i,a in enumerate(P):
   for j,b in enumerate(H):R[i+j]+=a*b
  P=R[:101]
 assert P[100]==bound
 print(tag,'verified',len(cache),'distinct local masks','seconds',time.monotonic()-start,'logbound',math.log10(bound),flush=True)
