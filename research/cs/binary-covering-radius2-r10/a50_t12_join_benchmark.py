from a50_t12_rank9_joins import *
import sys,time,hashlib
s=sig((3,12,48,192,768),0)
t=time.monotonic();r=join(s) if sys.argv[1]=='join' else feasible(s)
print(sys.argv[1],len(r),hashlib.sha256(repr(sorted(r)).encode()).hexdigest(),time.monotonic()-t,flush=True)
