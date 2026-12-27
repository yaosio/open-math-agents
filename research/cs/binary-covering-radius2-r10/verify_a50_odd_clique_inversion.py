from odd_pair_parity import *
for qn,expect in ((7,43),(8,85)):
 v=[1<<i for i in range(qn-1)]+[(1<<(qn-1))-1]
 A=invert(sum(1<<x for x in v),qn-1)
 assert A.bit_count()==expect and q(A)==sum(1<<x for x in v)
 print('PASS circuit',qn,'recovered size',A.bit_count())
for k,expect in ((3,33),(4,25)):
 v=[1<<i for i in range(k-1)]+[(1<<(k-1))-1]
 j=k-1;m=7-k;v += [1<<(j+i) for i in range(m)]+[((1<<m)-1)<<j]
 A=invert(sum(1<<x for x in v),6)
 assert A.bit_count()==expect and q(A)==sum(1<<x for x in v)
 print('PASS circuits',k,8-k,'recovered size',A.bit_count())
