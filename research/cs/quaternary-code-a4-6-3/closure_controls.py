import random,itertools
r=random.Random(142565)
tested=0;yes=0;no=0
for n in range(1,9):
 for rep in range(100):
  # identity matching is present; other edges arbitrary.
  E={(i,i) for i in range(n)}|{(i,j) for i in range(n) for j in range(n) if r.random()<.18}
  reach=[{i}|{j for a,j in E if a==i} for i in range(n)]
  for k in range(n):
   for i in range(n):
    if k in reach[i]:reach[i]|=reach[k]
  for q in range(10):
   # independently sampled forbidden left / right endpoints for outside words
   L={i for i in range(n) if r.random()<.3};R={i for i in range(n) if r.random()<.3}
   cl=set().union(*(reach[i] for i in L))
   a=not bool(cl&R)
   b=any(L<=S and not S&R and all(j in S for i,j in E if i in S) for S in ({i for i in range(n) if m>>i&1} for m in range(1<<n)))
   assert a==b,(n,E,L,R)
   if a:yes+=1
   else:no+=1
   tested+=1
print('independent exhaustive binary-choice controls',tested,'feasible',yes,'infeasible',no)
