from triangle_neighbors_bitparallel import *
def lifts(B,E,dat,choices):
 A0,Q,index,tag0,H=dat;n=N-3;free=[i for i in range(n) if i not in B]
 orig=[(r,c>>1&1) for r,c in B.values()]
 for u in choices:
  z=solve(B,free,u,0);eq=[]
  for es in E.values():
   G=[[],[]]
   for row,c in es:G[((row&z).bit_count()^c)&1].append((row,c>>1&1))
   for C in G:
    if len(C)==2:
     (a,b),(c,d)=C;eq.append((a^c,1^b^d))
  BB=elim(orig+eq,n)
  if BB is None:continue
  ff=[i for i in range(n) if i not in BB]
  if len(ff)>12:continue
  for v in range(1<<len(ff)):
   w=solve(BB,ff,v);L=[]
   for i,q in enumerate(Q):
    tag=tag0[i] if i in tag0 else ((z>>index[i])&1)|(((w>>index[i])&1)<<1)
    L.append(q^H[tag])
   assert len(set(L))==50
   missing=set(range(1,1024))-{a^b for a,b in combinations(L,2)}
   yield len(missing),sorted(L)
if __name__=='__main__':
 t=time.time();best=1000;tabs=set();n=0
 for p in Path('triangle-inputs').glob('*.two'):
  for row in p.read_text().splitlines():tabs.add(tuple(map(int,row.split())))
 for Q in tabs:
  B,ne,E,dat=prep_projected(Q,[0,256,512,768])
  if B is None:continue
  z=bitparallel(B,E)
  if z is None:continue
  alive,m=z
  for score,L in lifts(B,E,dat,setbits(alive)):
   n+=1
   if score<best:
    best=score;print('improved',best,'sec',round(time.time()-t,3),flush=True)
    Path('triangle-two-best.json').write_text(json.dumps(L))
 print('complete',n,'best',best,'seconds',time.time()-t)
