"""Estimate reduction from exchanging isomorphic disconnected components.
Existing exact groups and mappings remain unchanged; only compare coverage
modulo additional parent automorphisms. This is a sample, not a proof."""
import json,gzip,collections,time
from projection_bound import below,bits,induced
from disk_oracle import colors
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
sample={(int(r.split()[0]),int(r.split()[1])) for r in open('weighted-graph-sample.txt')}
def comps(P):
 B=below(P);unseen=(1<<len(P))-1;out=[]
 while unseen:
    q=unseen&-unseen;C=q;unseen^=q
    while q:
      N=0
      for x in bits(q):N|=(P[x]|B[x])&unseen
      C|=N;unseen^=N;q=N
    out.append(tuple(bits(C)))
 return out
def isomap(P,Q):
 if P==Q:return tuple(range(len(P)))
 a,s=colors(P);b,t=colors(Q)
 if s!=t:return None
 cand=[[j for j in range(len(Q)) if a[i]==b[j]]for i in range(len(P))]
 order=sorted(range(len(P)),key=lambda i:len(cand[i]));M={}
 def rec(k,used):
    if k==len(P):return tuple(M[i] for i in range(len(P)))
    i=order[k]
    for j in cand[i]:
      if used>>j&1:continue
      if any(bool(P[i]>>x&1)!=bool(Q[j]>>y&1)or bool(P[x]>>i&1)!=bool(Q[y]>>j&1) for x,y in M.items()):continue
      M[i]=j;r=rec(k+1,used|1<<j)
      if r is not None:return r
      del M[i]
    return None
 return rec(0,0)
def swaps(P):
 C=comps(P);cluster=[]
 for comp in C:
    if len(comp)<=1:continue
    Q=induced(P,sum(1<<i for i in comp))
    for rep,R in cluster:
       if len(R)!=len(Q):continue
       m=isomap(R,Q)
       if m is None:continue
       f=list(range(len(P)))
       for i,j in enumerate(m):f[rep[i]]=comp[j];f[comp[j]]=rep[i]
       assert sorted(f)==list(range(len(P)))
       assert all(bool(P[a]>>b&1)==bool(P[f[a]]>>f[b]&1)for a in range(len(P))for b in range(len(P)))
       yield f
       break
    else:cluster.append((comp,Q))
def calc(P,groups):
 n=len(P);B=below(P);cls=[(P[i],B[i])for i in range(n)]
 def canon(i,j):return tuple(sorted((cls[i],cls[j])))
 pairs=[(i,j)for i in range(n)for j in range(i+1,n)if not ((P[i]|B[i])>>j&1)]
 parent={canon(i,j):canon(i,j) for i,j in pairs}
 def find(a):
    while parent[a]!=a:parent[a]=parent[parent[a]];a=parent[a]
    return a
 def union(a,b):
    a,b=find(a),find(b)
    if a!=b:parent[b]=a
 perms=list(swaps(P))
 if not perms:return len(groups),0,len(parent),len(parent)
 for f in perms:
    for i,j in pairs:union(canon(i,j),canon(f[i],f[j]))
 required={find(a)for a in parent}
 rows=[{find(canon(i,j))for i,j in g[-1]}for g in groups]
 uncovered=set(required);selected=[]
 while uncovered:
    j=max(range(len(rows)),key=lambda j:len(rows[j]&uncovered))
    new=rows[j]&uncovered
    assert new
    selected.append(j);uncovered-=new
 return len(selected),len(perms),len(parent),len(required)
c=collections.Counter();by=collections.Counter();t=time.monotonic()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj
 if (sid,i) not in sample:continue
 rule=r['rule'];assert rule[0]=='grouped' and not rule[2],(sid,i,rule[0],len(rule[2]))
 P=tuple(r['P']);g=rule[1]
 q,p,a,b=calc(P,g)
 c['parents']+=1;c['groups']+=len(g);c['kept']+=q;c['old pairs']+=a;c['new pairs']+=b;c['parents with new sym']+=bool(p)
 if len(g)>q:by[len(P),r['b']]+=len(g)-q
print(c,'group savings',c['groups']-c['kept'],'largest savings',by.most_common(12),'sec',time.monotonic()-t)
