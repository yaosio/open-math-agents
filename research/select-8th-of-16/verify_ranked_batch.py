"""Independent check of ranked-cut benchmark certificates.  Adaptive
charges are checked by exact rank-partition enumeration, NOT the native
matching heuristic. Same-size previously verified median inputs and
smaller published numerical contracts retain their original status."""
import sys
from functools import lru_cache
import verify_no as V
from adaptive_exact_charge_probe import exact_charge
from projection_bound import below,bits,add
from symmetric_prefix_certificate import cut_data,eligible_extra
# Reuse the independent multi-batch checker initialization, then replace just
# the new witness checks; all original nonranked inferences remain unchanged.
s=open('verify_proved_batches.py').read();p=s.index('t=time.monotonic()')
exec(s[:p])
@lru_cache(maxsize=30000)
def ranked_cut(P,k,D,U,c,v):
 S,k2,X,Y,c0,Q=cut_data(P,D,U,k)
 assert V.bound(Q,k2)>=v
 if c==c0:return S,k2,X,Y,Q
 assert c>=c0 and exact_charge(P,D,U,k,c0)>=c,('ranked charge',P,k,D,U,c,c0)
 B=below(P)
 X=sum(1<<x for x in bits(D) if not P[x]&D)
 Y=sum(1<<y for y in bits(U) if not B[y]&U)
 return S,k2,X,Y,Q
V.checked_cut=ranked_cut
def check_tight(P,k,b,i,j,w):
 D,U,c,v,kind,dr,h=w;S,k2,X,Y,Q=ranked_cut(P,k,D,U,c,v);assert c+v==b
 if kind==1:return eligible_extra(i,j,D,U,S,X,Y)
 assert kind==0 and (1<<i|1<<j)&S==(1<<i|1<<j)
 ix={x:i for i,x in enumerate(bits(S))};x,y=ix[i],ix[j];assert dr in (0,1)
 return V.bound(add(Q,x,y)if dr==0 else add(Q,y,x),k2)>=h>v-1
V.check_tight=check_tight
# The generic batch checker expects its input by JSON stem.
exec(s[p:].replace('V.checked_cut.cache_clear()','V.checked_cut.cache_clear()'))
