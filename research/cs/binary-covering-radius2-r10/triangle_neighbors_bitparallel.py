from triangle_quotient_neighbors import *
from triangle_quotient_bitparallel import bitparallel
def setbits(n):
 while n:
  x=n&-n;yield x.bit_length()-1;n^=x
if __name__=='__main__':
 t=time.time();checked=0;stats=Counter()
 for H,tr,k in json.loads(Path('triangle-lift-eligible.json').read_text()):
  B,ne,E,dat=prepare(tuple(H),tuple(tr));Q=dat[1];H=dat[4]
  for cand in neighbors(Q,H):
   checked+=1;BB,ne,E,dat=prep_projected(cand,H)
   if BB is None:stats['xor contradiction']+=1;continue
   z=bitparallel(BB,E)
   if z is None:stats['unresolved >20 free']+=1;continue
   alive,n=z;stats['bit0 capacity fail']+=n-alive.bit_count()
   stats.update(check(BB,E,dat,setbits(alive)))
 print('all neighbors',checked,stats,'seconds',time.time()-t)
