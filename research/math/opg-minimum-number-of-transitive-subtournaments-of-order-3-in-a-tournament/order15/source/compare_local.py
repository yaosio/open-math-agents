"""Compare all per-orientation capacity vectors, not only histograms."""
import ctypes,mmap,sys,time,json
from collections import Counter
l=ctypes.CDLL(sys.argv[1]);l.profile.argtypes=[ctypes.c_uint,ctypes.POINTER(ctypes.c_uint8)];assert l.init_local7()==5596
b=(ctypes.c_uint8*8)();s=time.monotonic();counts=[Counter(),Counter()]
with open(sys.argv[2],'rb') as f:
    m=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
    assert len(m)==8*(1<<21)
    for v in range(1<<21):
        l.profile(v,b);p=bytes(b);assert p==m[8*v:8*v+8]
        counts[int(v>>18 in (2,5))][tuple(p)]+=1
j=json.load(open(sys.argv[3]))
for i,k in enumerate(('transitive','cyclic')):assert counts[i]=={tuple(p):n for p,n in j[k]}
print('Independent capacity vectors agree for all 2^21 orientations;',time.monotonic()-s,'seconds')
