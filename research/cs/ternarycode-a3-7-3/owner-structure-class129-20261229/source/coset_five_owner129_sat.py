"""Exact class129 search after a=29 proved by owner <=3 and weighted spectra.
Nine 3-owned roots (two locally possible types, unique halo), one 2-owner root
translated to zero. Encode ownership and all actual word-distance constraints.
"""
from coset_five_direct_sat import *
from coset_five_saturated_owner import model,E,P5
from itertools import combinations
def build():
 i=129;J=json.load(open('/tmp/a373-coset-five-normalization.json'));row=J[i];T=base+[tuple(row['type'])];s=tuple(row['s'])
 q=next(r for r in json.load(open('/tmp/a373-coset-five-owner-fast-94,129,138,144,146.json')) if r['i']==i)
 assert q['lower']==29 and q['smax']==0
 rule=q['rule'];priority=q['priority'];rank={j:k for k,j in enumerate(priority)}
 w,ins,out=model(T,s,tuple(rule['v']),rule['c']);A=spectral_survivors(T,s,i);A=A[A[:,out]>=29];assert len(A)==95 and np.all(A[:,out]==29)
 Y=[w(e,out) for e in E];local={}
 for I in combinations(range(5),3):
  G={}
  for j in I:
   for k in range(5):
    if rank[k]>=rank[j]:continue
    t=sub(E[j],E[k]);G[t]=[w(t,u) for u in ins if all(hd(w(t,u),Y[l])>=3 for l in I)]
  sol=[]
  def dfs(G,B):
   if not G:sol.append(B);return
   k=min(G,key=lambda z:len(G[z]))
   for v in G[k]:
    Q={z:[u for u in L if hd(u,v)>=3] for z,L in G.items() if z!=k}
    if all(Q.values()):dfs(Q,B+[v])
  dfs(G,[])
  if sol:assert len(sol)==1;local[I]=sol[0]
 assert set(local)=={(0,1,4),(0,2,4)}
 zero=(0,)*5;C=CNF(0)
 # normalized actual seven-trit words
 P0={t:[w(t,u) for u in ins] for t in P5};P1={t:w(t,out) for t in product(range(3),repeat=5) if sum(t)%3==1}
 V=sorted([v for G in P0.values() for v in G]+list(P1.values()));assert len(set(V))==405
 X={v:C.var() for v in V}
 M={t:C.var() for t in P5};C.add(M[zero])
 O3={(t,I):C.var() for t in P5 if t!=zero for I in local};B2={I:C.var() for I in combinations(range(5),2)}
 exact(C,binsum(C,list(O3.values())),9);exact(C,binsum(C,list(B2.values())),1)
 def addt(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
 owns={t:[] for t in P1};states=[]
 for (t,I),z in O3.items():
  C.add(-z,M[t]);g=tuple(addt(t,E[j]) for j in I)
  for y in g:owns[y].append(z);C.add(-z,X[P1[y]])
  shift=w(t,ins[0]);L=[addt(v,shift) for v in local[I]]
  for v in L:C.add(-z,X[v]);C.add(-z,-M[v[2:]])
  states.append((z,t,g,L+[P1[y] for y in g]))
 for t in P5:
  if t!=zero:
   q=[O3[t,I] for I in local];C.add(-M[t],*q)
   for a,b in combinations(q,2):C.add(-a,-b)
  q=[X[v] for v in P0[t]];C.add(M[t],*q)
  for a in q:C.add(-M[t],-a)
  for a,b in combinations(q,2):C.add(-a,-b)
 for I,z in B2.items():
  g=[E[j] for j in I]
  for y in g:owns[y].append(z);C.add(-z,X[P1[y]])
  for j in I:
   for k in range(5):
    if rank[k]<rank[j]:C.add(-z,-M[sub(E[j],E[k])])
 for t,q in owns.items():
  C.add(-X[P1[t]],*q)
  for a,b in combinations(q,2):C.add(-a,-b)
 # Explicit state-pair incompatibility improves propagation.
 for (a,t,ga,La),(b,u,gb,Lb) in combinations(states,2):
  if t==u or set(ga)&set(gb) or any(x!=y and hd(x,y)<3 for x in La for y in Lb) or any(x[2:]==u for x in La) or any(y[2:]==t for y in Lb):C.add(-a,-b)
 # Exact global pair incompatibilities on original words.
 for a,b in combinations(V,2):
  if hd(a,b)<3:C.add(-X[a],-X[b])
 # Exactly the surviving five occupancy profiles.
 groups=[[X[w(t,u)] for t in P5] if u!=out else [X[v] for v in P1.values()] for u in range(5)]
 bits=[binsum(C,g) for g in groups];flat=[x for b in bits for x in b]
 pats=[tuple((int(a)>>j)&1 for a,b in zip(row,bits) for j in range(len(b))) for row in A];C.add(bdd(C,flat,pats))
 f=Path('/tmp/a373-coset-five-owner129-sat.cnf');C.dump(f);print('vars',C.n,'clauses',len(C.C),'states',len(states),'occupancies',len(A),flush=True)
 return f,C,X,V
if __name__=='__main__':
 f,C,X,V=build();p=f.with_suffix('.drat');o=f.with_suffix('.out');t=time.monotonic();cad=sys.argv[1];lim=int(sys.argv[2])
 with o.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(p)],stdout=z).returncode
 print('rc',rc,'seconds',time.monotonic()-t,flush=True)
 if rc==10:
  M={int(v) for l in o.read_text().splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0};S=[w for w in V if X[w] in M];assert len(S)==100 and all(hd(a,b)>=3 for a,b in combinations(S,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in S)+'\n');print('ANSWER VERIFIED',flush=True)
