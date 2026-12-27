"""Exact necessary degree/cost budget on high-neighbor graph, no labeled graph search."""
from collections import Counter
from math import comb
import json
R=json.load(open('a49-18-nonzero-vertex-survivors.json'))
def cap6(E,S):
 if E<=98:return (24 if S==30 else 26),-1
 if E<=106:return 24,24
 if E<=110:return 25,25
 return 29,26
def max_deg(r,j,E,S):
 L1,L2=cap6(E,S)
 # r6 center (15 rectangle degree). Any multiple edge forces non-simplex, and all
 # non-simplex size6 shapes have at least one plane, i.e. >=3 multi-edge neighbors.
 states={(0,0,0)} # cost, high degree, number multi neighbors
 for i,other in enumerate(r):
  if i==j:continue
  nxt=set(states)
  for w,d,m in states:
   for c in range(1,min(other,6)//2+1):
    cost=w+other-1-c
    if cost<=max(L1,L2)-20 and d+c<=15:nxt.add((cost,d+c,m+(c>1)))
  states=nxt
 return max(d for w,d,m in states if (m==0 and w<=L1-20)or(m>=3 and w<=L2-20))
def check(S,h):
 E=sum((i+1)**2*c for i,c in enumerate(h));r=[i+2 for i,c in enumerate(h)for _ in range(c)if i];light=h[0]
 d=[comb(a,2)for a in r]
 high=[max_deg(r,j,E,S)if a==6 else min(d[j],sum(min(a,b)//2 for i,b in enumerate(r)if i!=j))for j,a in enumerate(r)]
 if sum(d[j]-high[j]for j in range(len(r)))>light:return False
 if sum(high)<sum(d)-light:return False
 # Cross high edges touching size6 have at most sum high-degree bounds from size6; remaining pairs bounded.
 a=[j for j,v in enumerate(r)if v==6];b=[j for j,v in enumerate(r)if v!=6]
 need=(sum(d)-light+1)//2
 if sum(high[j]for j in a)+sum(min(r[i],r[j])//2 for i in b for j in b if i<j)<need:return False
 return True
out={}
for s in ['18','22','26','30']:
 H=[h for h in R[s] if sum((i+1)**2*c for i,c in enumerate(h))>=98 and not any(h[5:])]
 rem=[h for h in H if check(int(s),h)]
 out[s]=rem
 print(s,len(H),'->',len(rem),'r6',sum(h[4]>0 for h in H),'->',sum(h[4]>0 for h in rem))
json.dump(out,open('a49-X6-general-weight-rem.json','w'))
