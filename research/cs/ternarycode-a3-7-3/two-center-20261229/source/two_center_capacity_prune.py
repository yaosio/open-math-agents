"""Exact necessary upper-capacity cuts for a one-remove/two-add category repair."""
import json,sys,time
from collections import defaultdict
import numpy as np
from scipy.sparse import coo_matrix,vstack,csr_matrix
from pathlib import Path
base=Path(sys.argv[1]);j=json.load(open(str(base)+'.slots'));cats=j['cats'];slots=j['slots'];xs=[x for c,x,sg in slots];ix={x:i for i,x in enumerate(xs)}
z=np.load(str(base)+'.master.npz');M=coo_matrix((z['v'],(z['r'],z['c'])),shape=tuple(z['shape'])).tocsr();U=z['ub']
# Relevant upper-only inequalities involving category variables and no negative terms.
rows=[];b=[]
for i in range(M.shape[0]):
 a=M.getrow(i)
 if np.isfinite(U[i]) and len(a.indices) and max(a.indices)<len(xs) and min(a.data)>=0:rows.append(a[:, :len(xs)]);b.append(int(U[i]))
# Translate all single-center aggregate support caps to linear category bounds.
data=json.load(open('/tmp/a373-unrestricted-occupancy.json'));AA=np.array(data['rows'],dtype=int);BB=np.array(data['rhs'],dtype=int);keys=data['keys'];idx={s:i for i,s in enumerate(keys)}
for h in range(2):
 for k,(a,c) in enumerate(zip(AA,BB)):
  if h==1 and k==len(BB)-1:continue
  r=np.array([a[idx[cats[c0][2+h]]] for c0,x,s in slots])
  if r.min()>=0:rows.append(csr_matrix(r[None,:]));b.append(int(c)-int(a[idx[7]]))
A=vstack(rows).tocsr();b=np.array(b)
print('linear capacity rows',A.shape,flush=True)
cy=json.load(open('/tmp/a373-two-center-xor.json'));cycles=[set(v) for v in cy['triangles']+cy['five_cycles']]
cat_slots=defaultdict(list)
for k,x,s in slots:cat_slots[k].append(x)
pred={b:a for ss in cat_slots.values() for a,b in zip(ss,ss[1:])}
def prune(keep):
 start=time.monotonic();B=set(keep);O=set(xs)-B
 removable=sorted(x for ss in cat_slots.values() for x in [max((y for y in ss if y in B),default=-1)] if x!=-1)
 rb={r:1<<i for i,r in enumerate(removable)};allmask=(1<<len(rb))-1
 allowed={x:allmask for x in O};pair={}
 def mask(v):return sum(rb.get(x,0) for x in v)
 for q in cycles:
  opt=q-B
  if len(opt)==1:allowed[next(iter(opt))]&=mask(q&B)
  elif len(opt)==2:
   v=tuple(sorted(opt));pair[v]=pair.get(v,allmask)&mask(q&B)
  elif not opt:raise AssertionError('base impossible')
 for x in O:
  if pred.get(x) in B:allowed[x]&=~rb.get(pred[x],0)
 raw=len(rb)*len(O)*(len(O)-1)//2
 def count():
  legal=0
  for x,y in __import__('itertools').combinations(sorted(O),2):
   r=allowed[x]&allowed[y]&pair.get((x,y),allmask)
   if pred.get(x) in O-{y} or pred.get(y) in O-{x}:r=0
   legal+=r.bit_count()
  return legal
 parity=count();selected=np.array([int(x in B) for x in xs]);slack=b-A@selected;active=0
 for i in range(A.shape[0]):
  row=A.getrow(i);out=[(xs[j],int(v)) for j,v in zip(row.indices,row.data) if xs[j] in O];r=[(xs[j],int(v)) for j,v in zip(row.indices,row.data) if xs[j] in rb]
  s=int(slack[i])
  if not out or s>=2*max(v for _,v in out):continue
  # even if base is not feasible, candidate must satisfy this inequality.
  active+=1;rm={}
  def threshold(k):
   if k<=0:return allmask
   if k not in rm:rm[k]=sum(rb[x] for x,v in r if v>=k)
   return rm[k]
  for x,v in out:
   if v>s:allowed[x]&=threshold(v-s)
  for (x,a),(y,c) in __import__('itertools').combinations(out,2):
   if a+c>s:
    q=tuple(sorted((x,y)));pair[q]=pair.get(q,allmask)&threshold(a+c-s)
 capcount=count();nedge=0;active_out=set()
 for x,y in __import__('itertools').combinations(sorted(O),2):
  rr=allowed[x]&allowed[y]&pair.get((x,y),allmask)
  if pred.get(x) in O-{y} or pred.get(y) in O-{x}:rr=0
  if rr:nedge+=1;active_out.update([x,y])
 print('patterns',raw,'-> parity',parity,'-> capacities',capcount,'allowed add pairs',nedge,'active outside slots',len(active_out),'active rows',active,'seconds',round(time.monotonic()-start,3),flush=True)
 return removable,allowed,pair,pred
if __name__=='__main__':
 manifest=json.load(open(str(base)+'.seedgroups.json'))
 for rec in manifest[:6]:
  print('case',rec['case'],rec['name'],flush=True);prune(rec['base'])
