import itertools
B=[v for v in range(16)if v.bit_count()%2==0];S=[v for v in range(16)if v.bit_count()%2==1]
M=[]
for k in range(1,5):
 best=999
 for C in itertools.combinations(S,k):
  d=[sum((b^s).bit_count()==1 for s in C)for b in B]
  if sum(v>0 for v in d)>7:continue
  best=min(best,4*k+sum(min(0,4-2*x)for x in d))
 M.append(best)
assert M==[4,8,10,12] and all(v>=3*k for k,v in enumerate(M,1))
print('PASS',M)
