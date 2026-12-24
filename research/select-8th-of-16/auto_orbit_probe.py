"""Compute exact parent automorphism generators after quotienting twins.
Stabilizer-chain generators are found by checked explicit isomorphism;
probe uses previous group coverage and does not alter proof graph."""
import json,gzip,collections,time
from projection_bound import below,bits
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
sample={(int(r.split()[0]),int(r.split()[1])) for r in open('weighted-graph-sample.txt')}
def quotient(P):
 B=below(P);cl={};ci=[];sizes=[];rep=[]
 for i,key in enumerate(zip(P,B)):
    j=cl.get(key)
    if j is None:j=len(cl);cl[key]=j;sizes.append(0);rep.append(i)
    ci.append(j);sizes[j]+=1
 Q=tuple(sum(1<<j for j,x in enumerate(rep) if P[i]>>x&1)for i in rep)
 return Q,sizes,ci
def colors(Q,sizes):
 B=below(Q);n=len(Q)
 def lab(x):
    d={k:i for i,k in enumerate(sorted(set(x)))}
    return [d[k]for k in x]
 c=lab([(sizes[i],Q[i].bit_count(),B[i].bit_count())for i in range(n)])
 for _ in range(n):
    t=lab([(c[i],tuple(sorted(c[j]for j in bits(Q[i]))),tuple(sorted(c[j]for j in bits(B[i]))))for i in range(n)])
    if t==c:break
    c=t
 return c
def generators(Q,sizes):
 n=len(Q);c=colors(Q,sizes);B=below(Q)
 cand=[[j for j in range(n)if c[i]==c[j]]for i in range(n)]
 seq=sorted(range(n),key=lambda i:(len(cand[i]),-((Q[i]|B[i]).bit_count())))
 fixed={};used=0
 def consistent(i,j,M):
    return all(bool(Q[i]>>a&1)==bool(Q[j]>>b&1)and bool(Q[a]>>i&1)==bool(Q[b]>>j&1)for a,b in M.items())
 def extend(M,used,rest):
    if not rest:return tuple(M[i]for i in range(n))
    i=min(rest,key=lambda i:sum(not(used>>j&1)and consistent(i,j,M)for j in cand[i]))
    nxt=[j for j in rest if j!=i]
    for j in cand[i]:
       if used>>j&1 or not consistent(i,j,M):continue
       M[i]=j;r=extend(M,used|1<<j,nxt)
       if r is not None:return r
       del M[i]
    return None
 for i in seq:
    for j in cand[i]:
      if j==i or used>>j&1 or not consistent(i,j,fixed):continue
      M=dict(fixed);M[i]=j
      f=extend(M,used|1<<j,[k for k in seq if k not in M])
      if f is not None:
        assert sorted(f)==list(range(n))
        assert all(sizes[i]==sizes[f[i]]for i in range(n))
        assert all(bool(Q[i]>>j&1)==bool(Q[f[i]]>>f[j]&1)for i in range(n)for j in range(n))
        yield f
    fixed[i]=i;used|=1<<i
def calc(P,groups):
 Q,sizes,ci=quotient(P);B=below(Q);n=len(Q)
 pairs=[(i,j)for i in range(n)for j in range(i,n)if (i!=j and not ((Q[i]|B[i])>>j&1))or(i==j and sizes[i]>=2)]
 parent={a:a for a in pairs}
 def find(a):
    while parent[a]!=a:parent[a]=parent[parent[a]];a=parent[a]
    return a
 def union(a,b):
    a,b=find(a),find(b)
    if a!=b:parent[b]=a
 perms=list(generators(Q,sizes))
 if not perms:return len(groups),0,len(parent),len(parent)
 for f in perms:
    for i,j in pairs:union((i,j),tuple(sorted((f[i],f[j]))))
 required={find(a)for a in parent}
 rows=[{find(tuple(sorted((ci[i],ci[j]))))for i,j in g[-1]}for g in groups]
 uncovered=set(required);selected=[]
 while uncovered:
    j=max(range(len(rows)),key=lambda j:len(rows[j]&uncovered))
    new=rows[j]&uncovered
    assert new
    selected.append(j);uncovered-=new
 return len(selected),len(perms),len(parent),len(required)
c=collections.Counter();by=collections.defaultdict(collections.Counter);t=time.monotonic()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj
 if (sid,i) not in sample:continue
 rule=r['rule'];assert rule[0]=='grouped' and not rule[2]
 P=tuple(r['P']);g=rule[1];q,p,a,b=calc(P,g)
 c['parents']+=1;c['groups']+=len(g);c['kept']+=q;c['old pairs']+=a;c['new pairs']+=b;c['parents with new sym']+=bool(p);c['generators']+=p
 by[len(P),r['b']]['groups']+=len(g);by[len(P),r['b']]['kept']+=q
print(c,'group savings',c['groups']-c['kept'],'sec',time.monotonic()-t)
print('largest group savings',sorted(((k,v['groups']-v['kept'],v['groups'])for k,v in by.items()),key=lambda a:-a[1])[:20])
json.dump([[n,b,dict(v)]for(n,b),v in by.items()],open('auto-orbit-sample-stats.json','w'))
