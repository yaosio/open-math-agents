import sys,os
from rank_sat_partial import solve
A={tuple(map(int,l.split()))for l in open('partial-profile-best-803.rules')}
k=int(sys.argv[1]);free=set(map(int,sys.argv[2:]))
mask,bits,L=(26,2,40)if k==3 else (113,80,47)
os.environ['PARTIAL_MASK']=str(mask)
solve(7,L,bits,A,free,None,'cadical195',100)
