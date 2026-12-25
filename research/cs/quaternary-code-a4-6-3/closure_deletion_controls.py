import random,itertools
r=random.Random(62525);a=b=0
for n in range(2,9):
 for rep in range(100):
  E={(i,i) for i in range(n)}|{(i,j) for i in range(n) for j in range(n) if r.random()<.25}
  for p in range(n):
   V=set(range(n))-{p}
   reach={i:{i}|{j for u,j in E if u==i and j in V} for i in V}
   for k in V:
    for i in V:
     if k in reach[i]:reach[i]|=reach[k]
   for t in range(4):
    l1={i for i in V if r.random()<.25};r1={i for i in V if r.random()<.25}
    l2={i for i in V if r.random()<.25};r2={i for i in V if r.random()<.25}
    c1=set().union(*(reach[i] for i in l1));c2=set().union(*(reach[i] for i in l2))
    exact=not bool((c1|c2)&(r1|r2))
    brute=any(l1|l2<=S and not S&(r1|r2) and all(j in S for i,j in E if i in S and j in V) for S in ({i for i in V if m>>i&1} for m in range(1<<n) if not m>>p&1))
    assert exact==brute
    if exact:a+=1
    else:b+=1
print('independent deleted-pair controls',a+b,'feasible',a,'infeasible',b)
