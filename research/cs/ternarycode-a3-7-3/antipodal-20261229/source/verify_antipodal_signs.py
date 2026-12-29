from itertools import product
import numpy as np
W=np.array([x for x in product(range(3),repeat=7) if x>tuple((-v)%3 for v in x) and sum(v!=0 for v in x)>=3],dtype=np.int8)
A=W[:,None];B=W[None,:];sa=A!=0;sb=B!=0
D=np.count_nonzero(A!=B,axis=2);E=np.count_nonzero(A!=(-B)%3,axis=2)
d=np.count_nonzero(sa!=sb,axis=2)
t=np.count_nonzero(sa&sb&(A!=B),axis=2);k=np.count_nonzero(sa&sb,axis=2)
assert np.array_equal((D>=3)&(E>=3),(d+t>=3)&(d+k-t>=3))
print('Verified all',len(W)**2,'ordered orbit pairs against direct seven-trit distance.')
