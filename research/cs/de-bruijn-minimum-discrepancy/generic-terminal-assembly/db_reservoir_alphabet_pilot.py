"""Compare a few structurally chosen cyclic interval boxes, not an
unbounded search. Exact domain census plus isolation of singleton-buffer
orbits from any other nontrivial buffer domain."""
import sys,time,collections,numpy as np
from db_reservoir_domains_fast import domains
def run(n,k,lo):
 st=time.perf_counter();W,B,O,oid,D,*_=domains(n,k,k,lo)
 hist=collections.Counter(map(len,D));nontriv={i for i,d in enumerate(D)if len(d)>1}
 iso=[];ps=[k**(n-1-i)for i in range(n)]
 for o,d in enumerate(D):
  if len(d)!=1:continue
  s=O[o][0];w=W[s];found=False
  for p,a in zip(ps,w):
   if any(oid[s+(b-int(a))*p]in nontriv for b in range(k)if b!=a):found=True;break
  if not found:iso.append(o)
 print(n,k,lo,'orbits',len(O),'empty',hist[0],'singleton',hist[1],'isolated singleton',len(iso),'nontriv',len(nontriv),'domain total',sum(map(len,D)),'sec',round(time.perf_counter()-st,3),flush=True)
 print('empty examples',[tuple(W[O[o][0]])for o,row in enumerate(D)if not row][:8],flush=True)
if __name__=='__main__':
 for n,k in [(5,6),(6,6),(5,7),(6,7)]:
  mid=k//2
  for lo in ([0]+list(range(2,mid+1)),[0]+[j-1 for j in range(2,mid)]+[mid],[0]+[j-1 for j in range(2,mid+1)] if k%2 else [0,0,mid]):
   run(n,k,lo)
