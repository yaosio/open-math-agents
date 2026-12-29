"""Mandatory five-word anchor in 4 or 5 graph isometry classes."""
import itertools,json,math
E=list(itertools.combinations(range(6),2));ei={e:i for i,e in enumerate(E)}
G=[tuple(ei[tuple(sorted((p[a],p[b])))] for a,b in E) for p in itertools.permutations(range(6))]
def graphs():
 seen=set();out=[]
 for q in itertools.combinations(range(15),4):
  A=[[] for _ in range(6)]
  for k in q:
   a,b=E[k];A[a].append(b);A[b].append(a)
  if max(map(len,A))>2:continue
  m=sum(1<<i for i in q)
  if m in seen:continue
  orb={sum(1<<p[i] for i in q) for p in G};seen|=orb
  W=[(0,)*7]
  for k in q:
   a,b=E[k];w=[0]*7;w[0]=1;w[a+1]=1+sorted(A[a]).index(b);w[b+1]=1+sorted(A[b]).index(a);W.append(tuple(w))
  tri=any(len(a)==2 and a[1] in A[a[0]] for a in A)
  out.append((W,tri,len(orb)))
 assert len(out)==5 and sum(not q[1] for q in out)==4
 return out
def d(a,b):return sum(x!=y for x,y in zip(a,b))
if __name__=='__main__':
 F=list(itertools.product(range(3),repeat=7));J=[];tot=0;tot_no=0
 for W,tri,n in graphs():
  assert len(W)==5 and all(d(a,b)>=3 for a,b in itertools.combinations(W,2))
  V=[w for w in F if all(d(w,a)>=3 for a in W)]
  F0={tuple(3-x-y if x!=y else x for x,y in zip(a,b)) for a,b in itertools.combinations(W,2) if d(a,b)==3}
  V0=[w for w in V if w not in F0]
  print([''.join(map(str,w)) for w in W],'triangle',tri,'orbit',n,'eligible',len(V),'no-triple eligible',len(V0))
  J.append(dict(words=W,triangle=tri,orbit=n,eligible=len(V),no_triple_eligible=len(V0)))
  tot+=math.comb(len(V),95)
  if not tri:tot_no+=math.comb(len(V0),95)
 print('four→five raw factor unrestricted',2*math.comb(1849,96)/tot,'no-triple',math.comb(1849,96)/tot_no)
 json.dump(J,open('/tmp/a373-five-anchor-patterns.json','w'))
