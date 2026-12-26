import json,collections
from pathlib import Path
def consistent(rows):
 piv={}
 for a,b in rows:
  while a:
   j=a.bit_length()-1
   if j in piv:
    c,d=piv[j];a^=c;b^=d
   else:piv[j]=(a,b);break
  if not a and b:return False
 return True
for dim in [8]:
 n=dim-1;N=1<<n;ALL=(1<<N)-1
 mons=[x for x in range(1,N)if x.bit_count()<=3];k=len(mons)
 E=[sum(1<<j for j,a in enumerate(mons)if x&a==a)for x in range(N)]
 ev={a:sum(1<<x for x in range(N)if x&a==a)for a in range(1,N) if a.bit_count()<=2}
 def carry(q):
  p=[q>>x&1 for x in range(N)]
  for j in range(n):
   for x in range(N):
    if x>>j&1:p[x]^=p[x^(1<<j)]
  seen=ans=0
  for x,b in enumerate(p):
   if b:
    v=ev[x];ans^=seen&v;seen^=v
  assert seen==q
  return ans
 C={}
 def car(q):
  if q not in C:C[q]=carry(q)
  return C[q]
 out=[]
 for i,m,pairs in json.load(Path(__file__).with_name(f'triply-even-20-28-quad{dim}.json').open()):
  F=[sum(v*(-1)**((x&a).bit_count()%2)for a,v in m)for x in range(N)]
  high=sum(1<<x for x,v in enumerate(F)if (v//16)&2)
  both=sum(1<<x for x,v in enumerate(F)if v)
  good=[]
  for a,b in pairs:
   a=int(a,16);b=int(b,16)
   # h_B = cubic+carry(q_B), h_T = cubic+carry(q_T)+1.
   cb=car(a);ct=car(b)^ALL
   rows=[]
   for x in range(N):
    u=1<<x
    if both&u:rows.append((E[x]|(E[x]<<k),((high^cb^ct)>>x)&1))
    elif a&u and not b&u:rows.append((E[x],(cb>>x)&1))
    elif b&u and not a&u:rows.append((E[x]<<k,(ct>>x)&1))
   if consistent(rows):good.append([hex(a),hex(b)])
   # orientation swap same consistency since constant corrections differ on each q side, need explicitly test
   cb=car(a)^ALL;ct=car(b)
   rows=[]
   for x in range(N):
    u=1<<x
    if both&u:rows.append((E[x]|(E[x]<<k),((high^cb^ct)>>x)&1))
    elif a&u and not b&u:rows.append((E[x],(cb>>x)&1))
    elif b&u and not a&u:rows.append((E[x]<<k,(ct>>x)&1))
   if consistent(rows):good.append([hex(b),hex(a)])
  print(i,len(pairs),len(good),flush=True)
  if good:out.append((i,m,good))
 Path(__file__).with_name('triply-even-20-28-cubic8.json').write_text(json.dumps(out))
