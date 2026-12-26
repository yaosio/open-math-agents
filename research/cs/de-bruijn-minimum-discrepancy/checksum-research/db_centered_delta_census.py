import itertools,collections,sys
def key(w):
 p=[(w[-1]-w[0]-1)%5]+[(a-b)%5 for a,b in zip(w,w[1:])]
 return min(tuple(p[i:]+p[:i])for i in range(len(w)))
for n in map(int,sys.argv[1:]):
 S={key(w)for w in itertools.product(range(3),repeat=n)}
 print(n,len(S),collections.Counter(sum(x if x<=2 else x-5 for x in d)for d in S),flush=True)
