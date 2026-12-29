"""Core slots are thresholds, not independent words. Close predecessor requirements before lifting."""
from separator_sign_solver import *
slotcat={x:k for k,x,sg in slots}
def close(q):
 return sorted({v for x in q for v in D[slotcat[x]][:D[slotcat[x]].index(x)+1]})
if __name__=='__main__':
 known=set(map(tuple,json.load(open('/tmp/a373-local-atlas6-clauses.json'))))
 cuts=set(map(tuple,json.load(open('/tmp/a373-incremental-cuts.json'))));known|=cuts
 counts=[0,0,0];records=[]
 for r in json.load(open('/tmp/a373-phase-manifest.json')):
  q=r['minimized'];v,n,s=solve(q,False)
  if v is False:
   z=q;counts[0]+=1
  else:
   z=close(q);vv,nn,ss=solve(z,False)
   assert vv is False or r['cert']=='DRAT'
   counts[1]+=1;counts[2]+=v is True
  new=expand(z)-known
  if not new:
   p=tuple(q)
   if p not in known:new={p}
  known|=new;cuts|=new
  records.append(dict(iteration=r['iteration'],core=q,closure=z,direct=v,new=len(new)))
  print(r['iteration'],len(q),len(z),v,len(new),len(cuts),flush=True)
 json.dump(sorted(cuts),open('/tmp/a373-phase-corrected-cuts.json','w'))
 json.dump(records,open('/tmp/a373-phase-corrected-manifest.json','w'),indent=2)
 print('counts direct/closed/actually-feasible',counts,'total',len(cuts),flush=True)
