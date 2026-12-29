"""Exact full rooted Hamming isometry classification of all centers in three 99-word seeds."""
from shell_augment import readw
import numpy as np,json,time
def profile(W):
 d=np.count_nonzero(W!=0,axis=1);cnt=np.array([np.bincount(W[:,i],minlength=3) for i in range(7)])
 return tuple(np.bincount(d,minlength=8)),tuple(sorted((int(a),min(int(b),int(c)),max(int(b),int(c))) for a,b,c in cnt))
def stats(W):
 cnt=np.array([np.bincount(W[:,i],minlength=3) for i in range(7)]);J={}
 for i in range(7):
  for j in range(7):
   if i!=j:J[i,j]=np.bincount(W[:,i]*3+W[:,j],minlength=9).reshape(3,3)
 return cnt,J
def iso(A,B):
 ca,ja=stats(A);cb,jb=stats(B);opts=[]
 for i in range(7):
  q=[]
  for j in range(7):
   for f in (1,2):
    perm=np.array([0,f,3-f]);inv=perm # both are involutions
    if np.array_equal(ca[i],cb[j][inv]):q.append((j,f))
  if not q:return None
  opts.append(q)
 order=sorted(range(7),key=lambda i:len(opts[i]));T={tuple(w) for w in B};assn={}
 def dfs(k,used):
  if k==7:
   out=np.zeros_like(A)
   for i,(j,f) in assn.items():out[:,j]=A[:,i]*f%3
   return dict(assn) if {tuple(w) for w in out}==T else None
  i=order[k]
  for j,f in opts[i]:
   if j in used:continue
   pf=[0,f,3-f];ok=True
   for h,(l,g) in assn.items():
    pg=[0,g,3-g]
    if not np.array_equal(ja[i,h],jb[j,l][np.ix_(pf,pg)]):ok=False;break
   if ok:
    assn[i]=(j,f);q=dfs(k+1,used|{j})
    if q is not None:return q
    del assn[i]
  return None
 return dfs(0,set())
if __name__=='__main__':
 classes=[];buckets={};records=[];t=time.monotonic()
 for name,W,deg in readw():
  for i in range(len(W)):
   R=(W-W[i])%3;P=profile(R);q=None
   for j in buckets.get(P,[]):
    q=iso(R,classes[j][2])
    if q is not None:
     records.append(dict(seed=name,center=i,representative=j,mapping=q));break
   if q is None:
    j=len(classes);classes.append((name,i,R));buckets.setdefault(P,[]).append(j);records.append(dict(seed=name,center=i,representative=j,mapping={k:(k,1) for k in range(7)}))
 print('centers',len(records),'exact classes',len(classes),'seconds',time.monotonic()-t)
 for j,(name,i,R) in enumerate(classes):print(j,name,i,sum(sum(x!=0 for x in w)==3 for w in R),'orbit',sum(r['representative']==j for r in records))
 json.dump(dict(representatives=[dict(seed=name,center=i) for name,i,R in classes],records=records),open('/tmp/a373-shell-augment-center-orbits.json','w'),indent=2)
