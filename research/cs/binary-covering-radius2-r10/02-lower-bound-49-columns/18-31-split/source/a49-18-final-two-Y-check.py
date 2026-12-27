from itertools import combinations
from collections import Counter
# Two exterior C=2 sites have Y=P (all five positive D sites). Their third
# companion site at h may be arbitrary. Normalize P affine shape and c=0.
def m(Z):return Counter(x^y for x,y in combinations(sorted(Z),2))
for P in [{0,1,2,3,4},{0,1,2,4,8}]:
 D=m(P);r=max(P).bit_length();mins=10**9;bad=[]
 for g in range(1,(1<<r)+1):
  k=r+(g==1<<r)
  for h in range(1,(1<<k)+1):
   if h==g:continue
   E=D[g]+D[h]+D[g^h]
   if E>2:continue
   B=(set(D)-{g,h})|{g^d for d in set(D)-{g,g^h}}
   T=P|{p^g for p in P}
   b=m(B);t=m(T);R=sum(v*t[d]for d,v in b.items())
   mins=min(mins,R)
   if R<=50:bad.append((g,h,E,R,len(B),len(T)))
 print('P rank',r,'min product',mins,'survivors',bad)
