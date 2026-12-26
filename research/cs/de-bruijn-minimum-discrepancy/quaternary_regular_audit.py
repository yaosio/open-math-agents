"""Independent exact connectivity audit of the word graph minus seven core orbits."""
from quaternary_seven_core import seven_core
import sys,time
for n in map(int,sys.argv[1:] or ['5','6','7','8','9','10']):
 t=time.perf_counter();d,_,_=seven_core(n);M=4**n;seen=bytearray(M)
 for s in d:seen[s]=1
 s=next(i for i in range(M)if not seen[i]);Q=[s];seen[s]=1
 weights=[4**i for i in range(n)]
 for x in Q:
  for b in weights:
   a=(x//b)%4
   for k in range(4):
    y=x+(k-a)*b
    if not seen[y]:seen[y]=1;Q.append(y)
 assert len(Q)+len(d)==M
 print(n,len(Q),len(d),round(time.perf_counter()-t,3),flush=True)
