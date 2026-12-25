import random,itertools
r=random.Random(62815);yes=no=0
for rep in range(1000):
 m=r.randrange(2,8);n=r.randrange(2,9);K=r.randrange(0,m+1);t=m+r.randrange(1,4)
 B=[r.randrange(1<<m) for i in range(n)]
 E={(i,j)for i in range(n)for j in range(i+1,n)if r.random()<.4}
 good=lambda X:all((a,b)not in E for a,b in itertools.combinations(X,2))
 S={B[i]|B[j]for i,j in itertools.combinations(range(n),2)if B[i]&B[j] and (i,j)not in E and (B[i]|B[j]).bit_count()<=K}

 V=set(S);Q=list(S);prof=[]
 for u in Q:
  if sum(bool(b) and not b&~u for b in B)>u.bit_count():prof.append(u)
  for s in S:
   if not u&s:continue
   v=u|s
   if v.bit_count()<=K and v not in V:V.add(v);Q.append(v)
 U={0};Q=[0]
 for u in Q:
  for s in prof:
   if u&s:continue
   v=u|s
   if v.bit_count()<=K and v not in U:U.add(v);Q.append(v)
 free=[i for i in range(n)if not B[i]]
 a=max(len(X)for l in range(len(free)+1)for X in itertools.combinations(free,l)if good(X))
 Xs=[X for z in range(n+1)for X in itertools.combinations(range(n),z)if good(X)]
 brute=any(m-u.bit_count()+len(X)>=t and u.bit_count()<=K for X in Xs for u in [__import__('functools').reduce(int.__or__,(B[i]for i in X),0)])
 calc=any(a+sum(bool(b) and not b&~u for b in B)>=t-m+u.bit_count() and any(len(X)>=t-m+u.bit_count() and all(not B[i]&~u for i in X)for X in Xs)for u in U)
 assert brute==calc,(B,E,m,n,K,t,brute,calc)
 if calc:yes+=1
 else:no+=1
print('connected profitable component controls',yes+no,'YES',yes,'NO',no)
