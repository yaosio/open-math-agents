"""Classify all length4 d3 six-sets under the full Hamming isometry group, by generators."""
from itertools import product,combinations
from collections import deque,Counter
W=list(product(range(3),repeat=4)); ix={w:i for i,w in enumerate(W)};D=lambda a,b:sum(x!=y for x,y in zip(W[a],W[b]));A=[sum(1<<j for j in range(81) if D(i,j)>=3) for i in range(81)];S=set()
def dfs(T,P):
 if len(T)==6:S.add(T);return
 while P.bit_count()>=6-len(T):
  x=P&-P;P-=x;i=x.bit_length()-1;dfs(T+(i,),P&A[i])
dfs((),(1<<81)-1);print('raw',len(S));G=[]
for j in range(3):
 p=list(range(4));p[j],p[j+1]=p[j+1],p[j];G.append([ix[tuple(w[i] for i in p)] for w in W])
for j in range(4):
 for a in (0,1):
  G.append([ix[w[:j]+(2*a+1-w[j],)+w[j+1:]] if w[j] in (a,a+1) else ix[w] for w in W])
reps=[]
while S:
 t=min(S);Q=deque([t]);orb={t}
 while Q:
  x=Q.popleft()
  for g in G:
   y=tuple(sorted(g[i] for i in x))
   if y not in orb:orb.add(y);Q.append(y)
 assert orb<=S;S-=orb;deg=tuple(sorted(sum(D(i,j)==4 for j in t) for i in t));reps.append((t,len(orb),deg))
print('full isometry classes',len(reps),*reps,sep='\n')
