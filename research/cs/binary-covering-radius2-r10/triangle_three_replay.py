from triangle_neighbors_bitparallel import *
t=time.time();tabs=set();total=0
for p in Path('triangle-inputs').glob('*.three'):
 for row in p.read_text().splitlines():
  total+=1;tabs.add(tuple(map(int,row.split())))
stats=Counter()
for Q in tabs:
 B,ne,E,dat=prep_projected(Q,[0,256,512,768])
 if B is None:stats['xor contradiction']+=1;continue
 z=bitparallel(B,E)
 if z is None:stats['unresolved >20 free']+=1;continue
 alive,n=z;stats['bit0 capacity fail']+=n-alive.bit_count()
 stats.update(check(B,E,dat,setbits(alive)))
print('raw candidate profiles',total,'distinct',len(tabs),stats,'seconds',time.time()-t)
