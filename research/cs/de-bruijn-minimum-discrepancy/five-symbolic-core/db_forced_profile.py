"""Exact forced-orbit criterion on one representative, and bipartite
matching of forced (uniform color) orbits to distinct free parents.
No claim of a full connected assignment from matching alone."""
import numpy as np,sys,time,json,itertools,collections
from db_reservoir_domains_fast import domains
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def missing_phase(w,k=5):
    N=len(w);first=[N]*k;last=[-1]*k
    for i,a in enumerate(w):first[a]=min(first[a],i);last[a]=i
    return any(last[a]<0 and last[(a+1)%k]<first[(a-1)%k]for a in range(k))

def census(n,k=5):
 st=time.perf_counter();W,B,O,oid,D,*_=domains(n,k,k,[0,2]);num=len(O)
 # Test exact iff domain singleton or empty (pure) for k=5.
 assert all(missing_phase(W[q[0]])==(len(D[i])<=1)for i,q in enumerate(O))
 print(n,'profile exact',num,'of',num,'sec',round(time.perf_counter()-st,3),flush=True)
 forced=[o for o,row in enumerate(D)if len(row)==1]
 free=[o for o,row in enumerate(D)if len(row)>1];fidx={o:i for i,o in enumerate(free)}
 by=[];deg=collections.Counter();no=[]
 powers=[k**(n-1-i)for i in range(n)]
 for o in forced:
  s=O[o][0];w=W[s];ng=set()
  # Every edit position in every F phase corresponds to one edit in
  # this representative, with letter translation appropriately undone.
  for i,a in enumerate(w):
   for b in range(k):
    if b!=a:
     j=oid[s+(b-int(a))*powers[i]]
     if j in fidx:ng.add(j)
  by.append(sorted(ng));deg[len(ng)]+=1
  if not ng:no.append(o)
 print('forced',len(forced),'free',len(free),'degree',sorted(deg.items()),'isolated',no,flush=True)
 # Exclude known pair conflict leaves 20,24 (core handles), plus isolated.
 rows=[(o,a)for o,a in zip(forced,by)if a and o not in {20,24}]
 rr=[];cc=[]
 for i,(o,a)in enumerate(rows):
  for p in a:rr.append(i);cc.append(fidx[p])
 mat=csr_matrix((np.ones(len(rr),dtype=np.int8),(rr,cc)),shape=(len(rows),len(free)))
 matching=maximum_bipartite_matching(mat,perm_type='column');miss=[rows[i][0]for i,j in enumerate(matching)if j<0]
 print('matching',len(rows)-len(miss),'of',len(rows),'unmatched',miss[:100],'elapsed',round(time.perf_counter()-st,3),flush=True)
 json.dump({'forced':len(forced),'free':len(free),'isolated':no,'miss':miss,'matching':{o:free[j]for (o,a),j in zip(rows,matching)if j>=0}},open(f'dbforced-matching-{n}-5.json','w'))
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):census(n)
