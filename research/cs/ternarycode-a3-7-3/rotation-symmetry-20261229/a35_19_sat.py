from itertools import product,combinations
from cnf_counter import CNF
import sys
W=list(product(range(3),repeat=5));C=CNF(len(W));C.add(1)
for i,a in enumerate(W):
 for j,b in enumerate(W[:i]):
  if sum(x!=y for x,y in zip(a,b))<3:C.add(-i-1,-j-1)
C.add(C.count(list(range(1,244)),19));C.dump(sys.argv[1]);print(C.n,len(C.C))
