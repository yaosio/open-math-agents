from triangle_quotient_lift import *
def solve(B,free,u,bit=0):
 z=sum(1<<i for j,i in enumerate(free) if u>>j&1)
 for j,(row,c) in sorted(B.items()):
  if ((row&z).bit_count()&1)!=((c>>bit)&1):z|=1<<j
 return z
def check(B,E,dat,choices=None):
 A0,Q,index,tag0,H=dat
 n=N-3;free=[i for i in range(n) if i not in B];stats=Counter()
 orig=[(r,c>>1&1) for r,c in B.values()]
 # sort groups smallest first; early quotient bit-capacity contradictions.
 G=sorted(E.values(),key=len)
 for u in (range(1<<len(free)) if choices is None else choices):
  z=solve(B,free,u,0);eq=[];remaining=[];bad=False
  for es in G:
   group=[[],[]]
   for row,c in es:group[((row&z).bit_count()^c)&1].append((row,c>>1&1))
   if min(map(len,group))<2:bad=True;break
   for C in group:
    if len(C)==2:
     (a,b),(c,d)=C;eq.append((a^c,1^b^d))
    else:remaining.append(C)
  if bad:stats['bit0 capacity fail']+=1;continue
  # Exact affine residual of tag bit1.
  BB=elim(orig+eq,n)
  if BB is None:stats['bit1 contradiction']+=1;continue
  ff=[i for i in range(n) if i not in BB];stats[f'bit1 free {len(ff)}']+=1
  if len(ff)>20:stats['unresolved']+=1;continue
  for v in range(1<<len(ff)):
   w=solve(BB,ff,v)
   if all(len({((a&w).bit_count()^b)&1 for a,b in C})==2 for C in remaining):
    L=[]
    for i,q in enumerate(Q):
     tag=tag0[i] if i in tag0 else ((z>>index[i])&1)|(((w>>index[i])&1)<<1)
     L.append(q^H[tag])
    assert len(set(L))==50 and len({a^b for a,b in combinations(L,2)})==1023
    Path('solution-a50.json').write_text(json.dumps(sorted(L))); print('FOUND',sorted(L),flush=True);raise SystemExit
 return stats
if __name__=='__main__':
 t=time.time();allstats=Counter()
 for H,tr,k in json.loads(Path('triangle-lift-eligible.json').read_text()):
  B,ne,E,dat=prepare(tuple(H),tuple(tr))
  if B is None:continue
  stats=check(B,E,dat);allstats.update(stats)
  print(H,k,stats,'sec',round(time.time()-t,3),flush=True)
 print('TOTAL',allstats,'sec',time.time()-t)
