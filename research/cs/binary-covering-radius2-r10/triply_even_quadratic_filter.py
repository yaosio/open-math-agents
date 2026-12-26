import json,collections
from pathlib import Path
def nullspace(rows,k):
 p={}
 for a in rows:
  while a:
   j=a.bit_length()-1
   if j in p:a^=p[j]
   else:p[j]=a;break
 out=[]
 for i in range(k):
  if i in p:continue
  u=1<<i
  for j,a in sorted(p.items()):
   if (a&u).bit_count()%2:u|=1<<j
  assert all((a&u).bit_count()%2==0 for a in p.values())
  out.append(u)
 return out
for d in (8,9):
 n=d-1;N=1<<n;c=collections.Counter();out=[]
 mons=[x for x in range(1,N)if x.bit_count()<=2];M=[sum((1<<j)for j,m in enumerate(mons)if x&m==m)for x in range(N)]
 for i,m in json.load(Path(__file__).with_name(f'triply-even-20-28-dim{d}.json').open()):
  F=[sum(v*(-1)**((x&a).bit_count()%2)for a,v in m)for x in range(N)]
  mask=sum(1<<x for x,v in enumerate(F)if not v)
  B=nullspace([M[x]for x,v in enumerate(F)if v],len(mons));c[len(B)]+=1
  Q=[sum(1<<x for x,a in enumerate(M)if (a&b).bit_count()%2)for b in B]
  vals=[0]
  for q in Q:vals+=[v^q for v in vals]
  pairs=[]
  # enumerate q_b and solve required q_t=1 on zero-spectrum points where q_b=0;
  # q_t arbitrary where q_b=1, automatically 0 on nonzero spectrum.
  for a in vals:
   rest=mask^a
   rows=[]; P={}
   while rest:
    z=rest&-rest;rest^=z
    eq=sum(1<<j for j,b in enumerate(Q)if b&z);rhs=1
    while eq:
     h=eq.bit_length()-1
     if h in P:eq^=P[h][0];rhs^=P[h][1]
     else:P[h]=(eq,rhs);break
    if not eq and rhs:break
   else:
    free=[j for j in range(len(Q))if j not in P]
    # one particular solution and basis
    for bits in range(1<<len(free)):
     u=sum(((bits>>j)&1)<<l for j,l in enumerate(free))
     for h,(x,y) in sorted(P.items()):
      if (x&u).bit_count()%2!=y:u|=1<<h
     b=0
     for j,q in enumerate(Q):
      if u>>j&1:b^=q
     assert a|b==mask
     if a<=b:
      # energy lower bound m_D=0
      ca=N-a.bit_count()-1;cb=N-b.bit_count()-1
      L=(N*48-1184-16*(ca+cb))//64
      if L>(a&b).bit_count():continue
      pairs.append((a,b))
  if len(B)>=14:print(d,i,len(B),len(pairs),flush=True)
  if pairs:out.append((i,m,[[hex(a),hex(b)]for a,b in pairs]))
 print(d,'null dims',c,'surviving shapes',len(out),'pairs',sum(len(a[2])for a in out),flush=True)
 Path(__file__).with_name(f'triply-even-20-28-quad{d}.json').write_text(json.dumps(out))
