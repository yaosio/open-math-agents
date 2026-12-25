from incidence_early_trigger_local import *
from complement_incidence_topologies import bins,total
from math import prod
from pathlib import Path
from collections import Counter
import re
def load_core_bounds():
 proved={}
 for n in (5,6):
  R=[]
  for E,a in connected_topologies(n).items():
   if n-len(set(x for e in E for x in e))+1==3 and not bridges(E):R.append((prod(total(tuple(b))for b in bins(E)),E))
  R.sort()
  f=open(f'incidence-core-small-n{n}.txt');nn,nt=map(int,next(f).split());assert nn==n and nt==len(R)
  thresholds=[]
  for _ in R:
   raw,L,k,z=map(int,next(f).split());thresholds.append(L)
   for j in range(z+k):next(f)
  for i,(raw,E) in enumerate(R):
   p=Path(f'incidence-core-exact-n{n}-{i}.log')
   if p.exists() and re.search(r'DONE ',p.read_text()):
    threshold=thresholds[i]
    proved[E]=threshold-1
 return proved
if __name__=='__main__':
 D=load_core_bounds();RANK3_CORE.update(D);bound.cache_clear()
 cut=[];rest=[]
 for E,a in connected_topologies(7).items():
  old=refined_bound(E);b=bound(E);r=7-len(set(x for e in E for x in e))+1
  if old>=51 and b<51:cut.append((E,a,r,old,b))
  if r==3 and bridges(E) and b>=51:rest.append((E,a,b))
 print('proved raw core bounds',len(D),'by variables',Counter(len(E)for E in D))
 print('extra excluded beyond prior751',len(cut),'by rank',Counter(r for E,a,r,o,b in cut))
 print('residual bridged rank3',len(rest),'hist',Counter(b for E,a,b in rest))
 print('non-DAG extra labeled mass',sum(count(E,a)-dag_count(E,a)for E,a,r,o,b in cut))
 for E,x in sorted(D.items()):print('CORE',E,'bound',x)
