from itertools import product,combinations
from collections import Counter,defaultdict
P=list(product(range(3),repeat=3));D=[[sum(a!=b for a,b in zip(p,q)) for q in P] for p in P]
adj=[sum(1<<j for j in range(27) if D[i][j]==1) for i in range(27)]
def bits(m):
 while m:b=m&-m;m^=b;yield b.bit_length()-1
def coloring(m):
 a=next(bits(m));b=next(bits(adj[a]&m));C={a:0,b:1};stack=[(a,b),(b,a)]
 while stack:
  u,v=stack.pop()
  for w in bits(adj[v]&m&~(1<<u)):
   q=3-C[u]-C[v]
   if w in C:
    if C[w]!=q:return None
   else:C[w]=q;stack.append((v,w))
 if len(C)!=m.bit_count() or any(C[i]==C[j] and D[i][j]<=2 for i,j in combinations(C,2)):return None
 return C
PT=defaultdict(list)
for l in open('../scratch-cache/six-component-pair-capacity.log'):
 if l.startswith('bad '):
  i,j,d,a,b=map(int,l.split()[1:]);PT[i,j,d].append((a,b))
def state(p,C):
 s=[0]*3
 for q,c in C.items():s[c]=max(s[c],3-D[p][q])
 return 9*s[0]+3*s[1]+s[2]
singles=defaultdict(list)
for l in open('../scratch-cache/six-component-capacity-templates.log'):
 if l.startswith('cap '):
  p,b,*m=map(int,l.split()[1:]);singles[p].append((sum(1<<i for i in m),b))
good={1<<i for i in range(27)};W=defaultdict(list)
for k in range(2,11):
 nxt=set()
 for m in good:
  n=0
  for i in bits(m):n|=adj[i]
  for j in bits(n&~m):nxt.add(m|1<<j)
 good=set()
 for m in sorted(nxt):
  C=coloring(m)
  if C is None:continue
  good.add(m);E=[(p,state(p,C)) for p in range(27) if not m>>p&1]
  for (p,i),(q,j) in combinations(E,2):
   for a,b in PT[i,j,D[p][q]]:
    if any(h&m==h and a>c for h,c in singles[p]) or any(h&m==h and b>c for h,c in singles[q]):continue
    if any(h&m==h and a>=c and b>=d for h,c,d in W[p,q]):continue
    W[p,q].append((m,a,b))
 print('size',k,'feasible connected',len(good),'templates',sum(map(len,W.values())),flush=True)
 if not good:break
assert not good
T=[(p,q,a,b,tuple(bits(m))) for (p,q),w in W.items() for m,a,b in w]
print('minimal global component-pair templates',len(T),Counter(len(m) for p,q,a,b,m in T))
for p,q,a,b,m in T:print('paircap',p,q,a,b,*m)
