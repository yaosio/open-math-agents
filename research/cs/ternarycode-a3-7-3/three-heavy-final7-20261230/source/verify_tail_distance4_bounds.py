from itertools import product
from collections import Counter,defaultdict
V=list(product(range(3),repeat=4))
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=3) for x in V]
B=[sum(1<<j for j,y in enumerate(V) if D(x,y)==4) for x in V]
H=defaultdict(Counter)
def dfs(P,S,n,e):
 H[n][e]+=1
 while P:
  b=P&-P;P^=b;i=b.bit_length()-1
  dfs(P&A[i],S|b,n+1,e+(S&B[i]).bit_count())
dfs(A[0],1,1,0)
H[0][0]=1
for n,h in sorted(H.items()):print(n,'min',min(h),'max',max(h),'counts',sorted(h.items()))
