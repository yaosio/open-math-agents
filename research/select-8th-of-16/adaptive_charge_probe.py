"""Guaranteed extra projection charge via disjoint conflicting lower/
upper charge pairs. Known successor/predecessor sets lie in the
retained middle. A strict precedence conflict guarantees one charge;
a weak equality conflict may fail only if that shared key is the
actual selected key. A matching certifies independent charges."""
from projection_bound import below,bits
from functools import lru_cache
import collections,gzip,json,random,sys,time

def matching(adj,nr):
 M=[-1]*nr
 def augment(i,seen):
  for j in bits(adj[i]&~seen[0]):
   seen[0]|=1<<j
   if M[j]<0 or augment(M[j],seen):
    M[j]=i;return True
  return False
 return sum(augment(i,[0])for i in range(len(adj)))

@lru_cache(maxsize=100000)
def charges(P,D,U,k):
 B=below(P);S=((1<<len(P))-1)&~(D|U)
 X=[];Y=[];c=0
 for x in bits(D):
  a=P[x]&~U
  if not a:c+=1
  elif not a&D:X.append((x,a))
 for y in bits(U):
  b=B[y]&~D
  if not b:c+=1
  elif not b&U:Y.append((y,b))
 if not X or not Y:return c,c
 strict=[0]*len(X);weak=collections.defaultdict(lambda:[0]*len(X))
 for i,(x,a)in enumerate(X):
  for j,(y,b)in enumerate(Y):
   if all(a&~P[z]==0 for z in bits(b)):strict[i]|=1<<j
   elif a==b and a.bit_count()==1:weak[a.bit_length()-1][i]|=1<<j
 # allow weaker conflicts for any possible selected key other than the shared key
 # a key with too many fixed predecessors/successors cannot be selected
 possible=[e for e in bits(S) if (B[e]&S).bit_count()<=k-D.bit_count()-1 and (P[e]&S).bit_count()<=S.bit_count()-(k-D.bit_count())]
 if not possible:return c,c
 n=len(Y)
 low=n
 for e in possible:
  adj=strict.copy()
  for r,rows in weak.items():
   if r!=e:
    for i,x in enumerate(rows):adj[i]|=x
  low=min(low,matching(adj,n))
  if low==0:break
 return c,c+low

if __name__=='__main__':
 G=json.load(gzip.open(sys.argv[1],'rt'));rng=random.Random(16);N=int(sys.argv[2]);sample=rng.sample(G['nodes'],min(N,len(G['nodes'])));stats=collections.Counter();examples=[];t=time.monotonic()
 for _,i,r in sample:
  P=tuple(r['P']);k=r['k'];tag,*w=r['rule']
  if tag=='project':cuts=[w[:3]]
  elif tag=='branch':cuts=list(set(tuple(m[3:6]) for m in w[0] if m[0] in ('retained','extra')))
  else:continue
  for D,U,c in cuts:
   a,b=charges(P,D,U,k)
   if a<c:continue # certain recorded charges are based on a stronger cut transform
   stats['cuts']+=1
   if b>c:stats['improved']+=1;stats['extra']+=b-c
   if b>c and len(examples)<10:examples.append((P,k,D,U,c,a,b))
 print(dict(stats),'sec',round(time.monotonic()-t,2));print('examples',examples)
