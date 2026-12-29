from itertools import product
W=[p for p in product(range(3),repeat=5) if sum(p)%3==0];ix={p:i for i,p in enumerate(W)};A=[sum(1<<j for j,b in enumerate(W) if sum(x!=y for x,y in zip(a,b))>=3) for a in W];X=set();nodes=0
def dfs(P,k,S):
 global nodes;nodes+=1
 if k==0:X.add(tuple(sorted(S)));return
 while P:
  if P.bit_count()<k:return
  bad=0;q=P
  while q:
   t=q&-q;q-=t;v=t.bit_length()-1
   if (P&A[v]).bit_count()<k-1:bad|=t
  if not bad:break
  P&=~bad
  if P.bit_count()<k:return
 if P.bit_count()<k:return
 vs=[i for i in range(81) if P>>i&1];v=min(vs,key=lambda i:(P&A[i]).bit_count());dfs((P&~(1<<v))&A[v],k-1,S+[v]);dfs(P&~(1<<v),k,S)
dfs(A[0],9,[0]);R={tuple(sorted(ix[tuple(map(int,w))] for w in l.split())) for l in open('/tmp/a373-zero5-10.txt') if '00000' in l.split()};assert X==R
G=[[ix[tuple((a+b)%3 for a,b in zip(w,t))] for w in W] for t in W];S={tuple(sorted(g[i] for i in R)) for R in X for g in G};L={tuple(sorted(ix[tuple(map(int,w))] for w in l.split())) for l in open('/tmp/a373-zero5-10.txt')};assert S==L
print('independent normalized and full catalogues verified',len(X),len(S),'nodes',nodes)
