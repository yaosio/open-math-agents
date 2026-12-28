import ctypes,itertools,random,time,numpy as np
C=itertools.combinations;T=list(C(range(16),3));E=list(C(range(16),2));eid={e:i for i,e in enumerate(E)};V=[list(range(4*g,4*g+4))+list(range(12,16)) for g in range(3)];LE=list(C(range(8),2));L=[[eid[v[i],v[j]] for i,j in LE] for v in V]
l=ctypes.CDLL('tt3/source/local8profile.so');l.init_local8()
r=ctypes.CDLL('tt3/source/repair16same.so');r.init_repair();r.find_repair.argtypes=[ctypes.c_uint64,ctypes.c_uint64,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int),ctypes.c_int,ctypes.c_uint64]
A=np.array([(a,b,63^a^b) for a in range(64) for b in range(64) if not a&b]).T
rng=random.Random(23);n=fail=rob=0;ts=time.monotonic();buf=(ctypes.c_int*211)()
# sample deliberately weak local types from minimum profile witnesses plus random strong third
mins=[int(x.split()[0]) for x in open('tt3/results/minlocal8base-0.txt') if int(x.split()[1])<6]
while fail<100:
 ps=[];ms=[]
 for g in range(3):
  if g<2:m=rng.choice(mins)
  else:
   m=rng.getrandbits(22)|(sum(1<<LE.index(e) for e in [(4,5),(4,6),(5,6)]))
   if any(all(m>>LE.index((i,j))&1 for j in range(4,7)) for i in range(4)):break
  p=(ctypes.c_uint8*64)();l.profile8(m,p);ps.append(np.array(p));ms.append(m)
 if len(ps)!=3:continue
 n+=1
 if sum(p[A[g]] for g,p in enumerate(ps)).max()>=19:continue
 fail+=1
 v=0
 for g,m in enumerate(ms):
  for i,j in enumerate(L[g]):
   if m>>i&1:v|=1<<j
 for i in range(4):
  for j in range(4):
   es=list(C((i,4+j,8+(i^j)),2));o=rng.choice((0,1,3,4,6,7))
   for k,e in enumerate(es):
    if o>>k&1:v|=1<<eid[e]
 z=r.find_repair(v&((1<<64)-1),v>>64,0,0,1,buf,1,rng.getrandbits(64));rob+=z
 if fail%10==0:print(n,fail,rob,time.monotonic()-ts,flush=True)
