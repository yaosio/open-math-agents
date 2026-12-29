"""Count every size-6 length-four d3 code and quotient by the double-cycle normalizer on its suffix."""
from itertools import product, permutations
W=list(product(range(3),repeat=4));index={v:i for i,v in enumerate(W)};P=list(permutations(range(3)));N=81
A=[sum(1<<j for j,y in enumerate(W) if sum(a!=b for a,b in zip(x,y))>=3) for x in W]; S=set()
def dfs(T,P):
 if len(T)==6:S.add(T);return
 while P.bit_count()>=6-len(T):
  b=P&-P;P-=b;i=b.bit_length()-1;dfs(T+(i,),P&A[i])
dfs((),(1<<N)-1);print('all six-word codes',len(S),flush=True)
U={t for t in S if all(len(set(W[x][:3]))>1 for x in t)}
G=[tuple(index[(s[w[p[0]]],s[w[p[1]]],s[w[p[2]]],t[w[3]])] for w in W) for p,s,t in product(P,repeat=3)]
for name,T in [('M',U),('D',S)]:
 raw=len(T);reps=[]
 while T:
  x=min(T);reps.append(x);orb={tuple(sorted(g[i] for i in x)) for g in G};assert orb<=T;T-=orb
 print(name,raw,'representatives',len(reps),flush=True)
 open('/tmp/a373-six'+name+'.txt','w').write('\n'.join(' '.join(map(str,r)) for r in reps)+'\n')
