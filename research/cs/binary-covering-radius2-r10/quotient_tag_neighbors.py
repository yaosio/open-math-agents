from quotient_tag_lift import *
import time
def neighbors(q,p):
 r=[0]*1024
 for i,j in itertools.combinations(range(len(q)),2):r[q[i]^q[j]]+=1
 Q=list(range(1024));Q=[x for x in Q if not x&p]
 seen=set()
 for i,x in enumerate(q):
  rem=q[:i]+q[i+1:]
  rr=r.copy()
  for y in rem:rr[x^y]-=1
  need=[d for d in Q if rr[d]<(2 if d else 1)]
  # A projected point may have multiplicity at most2.
  counts=collections.Counter(rem)
  admissible=set(Q)
  for d in need:
   n=(2 if d else 1)-rr[d]
   admissible&={v^d for v,c in counts.items() if c>=n}
   if not admissible:break
  for y in admissible:
   if y==x or counts[y]>=2:continue
   a=tuple(sorted(rem+[y]))
   if a not in seen:
    seen.add(a);yield a
if __name__=='__main__':
 A=[0]+json.loads(Path(sys.argv[1]).read_text());t=time.time()
 for g in [758,995]:
  Q=project(A,g);p=1<<(g.bit_length()-1)
  N=list(neighbors(Q,p));print(g,len(N),'sec',time.time()-t)
  for q in N:
   # add an arbitrary tag to each second copy; actual lift found independently
   B=[];seen=set()
   for x in q:B.append(x^g if x in seen else x);seen.add(x)
   s=system(B,g)
   if s is None:raise Exception('bug')
   eq,C=s;b=eliminate(eq,len(B))
   if b is not None:print('consistent',g,'free',len(B)-len(b))
