import itertools,collections,json
D=json.load(open('a49-X5-plane-coset-rem.json'))
Xshapes=[{0,1,2,4,8},{0,1,2,3,4}]
def gen(s,n,rem,c):
 if not n:
  if not rem:yield c
  return
 for k in range(min(s[0],rem)+1):
  yield from gen(s[1:],n-1,rem-k,c+(k,))
def allh(X):
 R=set();n=0
 for u,v in itertools.permutations(set(range(16))-X,2):
  B=X|{u};T=X|{v};C=collections.Counter(x^y for x in B for y in T)
  if max(C.values())>5:continue
  lo=[max(1,C[i])for i in range(16)];remaining=41-sum(lo)
  if remaining<0:continue
  for a in gen([5-x for x in lo[1:]],15,remaining,()):
   cnt=[lo[0]]+[x+y for x,y in zip(lo[1:],a)]
   h=tuple(cnt.count(r)for r in range(2,6));R.add(h);n+=1
 return R,n
R=set()
for X in Xshapes:
 h,n=allh(X);print('shape',sorted(X),'distinct local h',len(h),'labels',n);R|=h
def fit(ext):
 items=sorted([j+1 for j,n in enumerate(ext)for _ in range(n)],reverse=True)
 def rec(j,b):
  if j==len(items):return True
  x=items[j]
  for k,y in enumerate(b):
   if y>=x and (not k or y!=b[k-1]):
    v=list(b);v[k]-=x
    if rec(j+1,tuple(sorted(v))):return True
  return False
 return rec(0,(1,4,4,4,4,4))
for S,hs in D.items():
 for h in hs:
  E=sum((i+1)**2*n for i,n in enumerate(h))
  if E<126 or not h[3]:continue
  cand=[r for r in R if all(x<=y for x,y in zip(r,h)) and fit(tuple(y-x for x,y in zip(r,h)))]
  print(S,h[:4],'E',E,'local profiles',len(cand),'examples',cand[:2])
