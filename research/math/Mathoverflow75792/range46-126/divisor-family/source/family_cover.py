"""Find reusable divisor families covering many proof rows without enumerating unrestricted search space."""
import json,sys,math,collections,time
sys.set_int_max_str_digits(0);D=json.load(open(sys.argv[1]));K=int(sys.argv[2]) if len(sys.argv)>2 else 30000;T=time.perf_counter();F0={2:5,3:2,5:2,7:1,11:1,13:1,31:1,41:1,61:1,151:1,331:1,1321:1};E={}
for r in D:
 for p,e in r['fs']:E[p]=max(E.get(p,0),e)
shift={};z=0
for p,e in E.items():shift[p]=z;z+=e

def mask(f):return sum(((1<<e)-1)<<shift[p] for p,e in f.items())
rows=[(mask(dict(r['fs'])),len(r['direct'])//2,dict(r['fs']),r['m']) for r in D];remaining=list(range(len(rows)));groups=[]
def size(f):return math.prod(e+1 for e in f.values())
def cover(f):
 m=mask(f);return [i for i in remaining if rows[i][0]&~m==0]
def merge(a,b):c=dict(a);c.update({p:max(e,c.get(p,0)) for p,e in b.items()});return c

def add(f):
 global remaining
 cov=cover(f);s=sum(rows[i][1] for i in cov);groups.append((f,cov));rem=set(cov);remaining=[i for i in remaining if i not in rem];print('family',len(groups),'size',size(f),'rows',len(cov),'splits',s,'remaining',len(remaining),'total family slots',sum(size(x) for x,_ in groups),flush=True)
add(F0)
for _ in range(12):
 if len(remaining)<100:break
 cand=[]
 top=sorted(remaining,key=lambda i:rows[i][1],reverse=True)[:160]
 # candidates from top heavy rows and their close supports
 for i in top:
  f=rows[i][2]
  if size(f)>K:continue
  cov=cover(f);score=(len(cov)+sum(rows[j][1] for j in cov)/100)/(size(f)**.5)
  cand.append((score,f,cov))
 for score,f,cov in sorted(cand,key=lambda x:x[0],reverse=True)[:12]:
  for i in top[:100]:
   g=merge(f,rows[i][2]);sz=size(g)
   if sz>K or sz==size(f):continue
   cv=cover(g);sc=(len(cv)+sum(rows[j][1] for j in cv)/100)/(sz**.5);cand.append((sc,g,cv))
 if not cand:break
 score,f,cov=max(cand,key=lambda x:x[0]);
 if len(cov)<30:break
 add(f)
print('remaining rows',len(remaining),'splits',sum(rows[i][1] for i in remaining),'seconds',time.perf_counter()-T)
json.dump({'groups':[{'factors':list(f.items()),'rows':[rows[i][3] for i in cv]} for f,cv in groups],'outside':[rows[i][3] for i in remaining]},open(sys.argv[1].replace('rows-','families-'),'w'))
