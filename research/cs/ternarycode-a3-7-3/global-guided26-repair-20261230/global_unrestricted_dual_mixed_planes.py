"""Compose several empty plane literals with actual-word guards.
Same exact weighted dual identity as global_unrestricted_dual_mixed_plane;
greedily choose up to 6 plane emptiness assumptions that most reduce
the attainable deficit weight and raise RHS. If successful, the selected
partial word set forces at least one of those plane occupancy gates.
"""
import sys,json
from pathlib import Path
from global_unrestricted_anticode_conditional_dual import rows,K,N,ALL,bits,blocked
def bound(P,w):
 z=0
 while P:
  Q=P;mx=0
  while Q:
   v=max(bits(Q),key=lambda x:(w[x],(K[x]&Q).bit_count()));mx=max(mx,w[v]);P^=1<<v;Q&=K[v]
  z+=mx
 return z
F=json.load(open(sys.argv[1]));out=[]
for j,r in enumerate(F):
 S=r['words'];c=[0]*N
 for i,z in r['dual']:
  for v in rows[i]:c[v]+=z
 w=[max(0,r['scale']-v) for v in c];e=[max(0,v-r['scale']) for v in c];D=sum(1<<i for i,v in enumerate(w) if v);G=100*r['scale']-r['upper']
 Q=[(z,i,sum(1<<v for v in rows[i])) for i,z in r['dual'] if i>=2187]
 seen=set();local=[]
 def cert(B,E):
  P=D&~blocked(B);g=G+sum(e[v] for v in B)
  for z,i,mask in E:
   if any(mask>>v&1 for v in B):return None
   P&=~mask;g+=z
  h=bound(P,w);return h<g,h,g,P.bit_count()
 for x in S:
  B=[v for v in S if v!=x];P=D&~blocked(B);E=[]
  choices=[q for q in Q if not any(q[2]>>v&1 for v in B)]
  for it in range(6):
   if not choices:break
   # Cheap exact gain ranking before weighted conflict clique cover.
   z,i,mask=max(choices,key=lambda q:q[0]+sum(w[v] for v in bits(P&q[2])))
   E.append((z,i,mask));choices.remove((z,i,mask));P&=~mask
   p=cert(B,E)
   if p and p[0]:
    # prune row guards and actual word guards independently.
    for q in list(E):
     T=[a for a in E if a!=q];t=cert(B,T)
     if t and t[0]:E=T;p=t
    T=list(B)
    for v in list(T):
     C=[a for a in T if a!=v];t=cert(C,E)
     if t and t[0]:T=C;p=t
    key=(tuple(sorted(T)),tuple(sorted(q[1] for q in E)))
    if key not in seen:
     seen.add(key);local.append(dict(dual=j,words=T,planes=[q[1] for q in E],upper=p[1],required=p[2],deficient=p[3]))
    break
 print(j,'size',len(S),'implications',len(local),'shortest',min((len(q['words'])+len(q['planes']) for q in local),default=0),'min guard',min((len(q['words']) for q in local),default=0),flush=True);out.extend(local)
Path(sys.argv[2]).write_text(json.dumps(out));print('END',len(out),flush=True)
