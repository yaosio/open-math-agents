"""Exact candidate endpoint orbits in maximal reachability saturation.
Safe maximal-graph reachability, parity and SCC-face capacity bounds.
Automorphisms preserve template and endpoint threshold; reversal
isomorphisms exchange endpoints. No negative claim for untested orbits.
"""
from pathlib import Path
from collections import Counter,defaultdict
import sys,json
import row_family_saturation as r
N=128;n=7
def rule_set(f):return frozenset(tuple(map(int,x.split()))for x in Path(f).read_text().splitlines())
def rev(A):return frozenset((p if p//2!=e//2 else e,e^1)for p,e in A)
def isos(A,B):
 if len(A)!=len(B):return []
 def sig(G):return [(sum(p==v for p,e in G),sum(e==v for p,e in G),int((v,v^1)in G),int((v^1,v)in G))for v in range(14)]
 a,b=sig(A),sig(B);opts=[[j^s for j in range(0,14,2)for s in (0,1)if a[2*i]==b[j^s]and a[2*i+1]==b[(j^s)^1]]for i in range(7)]
 order=sorted(range(7),key=lambda i:len(opts[i]));m=[None]*14;out=[]
 def rec(k,used):
  if k==7:out.append(tuple(m));return
  i=order[k]
  for v in opts[i]:
   if used>>(v//2)&1:continue
   m[2*i]=v;m[2*i+1]=v^1
   if all((m[p],m[e])in B for p,e in A if m[p]!=None and m[e]!=None):rec(k+1,used|1<<(v//2))
   m[2*i]=m[2*i+1]=None
 rec(0,0);return out
def stateperm(m):
 return [sum(1<<(m[2*i+(u>>i&1)]//2)for i in range(7)if m[2*i+(u>>i&1)]&1)for u in range(128)]
def cap(sizes,p,q,M):
 a,b=sizes[p],sizes[p^1]
 if not a or p!=q and not b:return -10**9
 z=min(2*a-1,2*b+1)if p==q else 2*min(a,b)
 z=min(z,M+1)
 if z%2!=(1 if p==q else 0):z-=1
 return z if z>0 else -10**9
def bounds(f):
 A=r.read(f);R=r.reach(A);back=[sum(1<<u for u in range(N)if R[u]>>v&1)for v in range(N)]
 C=[-1]*N;groups=[]
 for u in range(N):
  if C[u]>=0:continue
  v=[x for x in range(N)if R[u]>>x&1 and R[x]>>u&1]
  for x in v:C[x]=len(groups)
  groups.append(v)
 K=len(groups);E=[set()for _ in groups];inc=[0]*K
 for e,m in enumerate(A):
  while m:
   b=m&-m;u=b.bit_length()-1;m^=b;v=u^(1<<(e//2))
   if C[u]!=C[v]:E[C[u]].add((C[v],u.bit_count()%2))
 for z in E:
  for c in {x for x,p in z}:inc[c]+=1
 Q=[i for i,x in enumerate(inc)if not x]
 for a in Q:
  for c in {x for x,p in E[a]}:
   inc[c]-=1
   if not inc[c]:Q.append(c)
 assert len(Q)==K
 M=[0,1,3,7,15,29,39,127];local=[]
 for v in groups:
  fixed=0
  for x in v:fixed|=x^v[0]
  sz=[sum(x.bit_count()%2==p for x in v)for p in (0,1)]
  local.append([[cap(sz,p,q,M[fixed.bit_count()])for q in (0,1)]for p in (0,1)])
 ub={}
 for c in range(K):
  for p in (0,1):
   D=[[-10**9,-10**9]for _ in groups];D[c][p]=0;out=[[-10**9,-10**9]for _ in groups]
   for a in Q:
    for q in (0,1):out[a][q]=max(D[a][i]+local[a][i][q]for i in (0,1))
    for b,q in E[a]:D[b][q^1]=max(D[b][q^1],out[a][q])
   ub[c,p]=out
 even=sum(1<<s for s in range(N)if s.bit_count()%2==0)
 candidates=[];reachn=parn=sccn=0
 for s in range(N):
  p=s.bit_count()%2
  for t in range(N):
   if (t.bit_count()%2)==p or not R[s]>>t&1:continue
   reachn+=1;V=R[s]&back[t]
   if min((V&even).bit_count(),(V&~even).bit_count())<26:parn+=1;continue
   if ub[C[s],p][C[t]][p^1]<52:sccn+=1;continue
   candidates.append((s,t))
 return candidates,reachn,parn,sccn,Counter(map(len,groups))
def reps(f):
 A=rule_set(f);direct=[stateperm(p)for p in isos(A,A)];reverse=[stateperm(p)for p in isos(rev(A),A)];C,reachn,p,s,sizes=bounds(f);S=set(C);reps=[]
 while S:
  a,b=min(S);O={(g[a],g[b])for g in direct}|{(g[b],g[a])for g in reverse}
  # Every bound above is invariant under direct and reversing isomorphisms.
  assert O<=set(C)
  reps.append((a,b,len(O)));S-=O
 print(f,'direct autos',len(direct),'reverse autos',len(reverse),'reachable odd',reachn,'parity cut',p,'SCC cut',s,'remaining pairs',len(C),'orbits',len(reps),'starts',len(set(a for a,b,m in reps)),'SCC sizes',dict(sizes),flush=True)
 return reps
if __name__=='__main__':
 for f in sys.argv[1:]:
  q=reps(f);Path(f.replace('.rules','-pair-orbits.json')).write_text(json.dumps(q))
