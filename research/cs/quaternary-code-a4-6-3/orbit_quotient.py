from pathlib import Path
import sys,json,itertools,collections
f=sys.argv[1];G=json.loads(Path(sys.argv[2]).read_text());g=int(sys.argv[3]);d=int(sys.argv[4]);tag=sys.argv[5]
C=Path(f).read_text().split();n=len(C[0]);N=4**n
def encode(s):return sum(int(a)<<(2*i)for i,a in enumerate(s))
def dec(w):return tuple(w>>(2*i)&3 for i in range(n))
def apply(w,z):
 x=dec(w)
 if 'translation'in z:return encode([a^b for a,b in zip(x,z['translation'])])
 v=[0]*n
 for i,j,p in z['assign']:v[j]=p[x[i]^z['root'][i]]^z['target'][j]
 return encode(v)
M=[apply(w,G[g])for w in range(N)]
def hd(a,b):
 x=a^b;return ((x|(x>>1))&0x5555).bit_count()
O={};oi={}
for w in range(N):
 if w in oi:continue
 a=[w];v=M[w]
 while v!=w:a.append(v);v=M[v]
 for x in a:oi[x]=w
 if all(hd(x,y)>=d for x,y in itertools.combinations(a,2)):O[w]=a
base=sorted({oi[encode(w)]for w in C});U=set(map(encode,C));assert set().union(*(set(O[w])for w in base))==U
sizes={len(v)for v in O.values()};assert len(sizes)==1, sizes
s=sizes.pop();inds={w:i for i,w in enumerate(base)};B=[]
# resource-owner signatures on orbit level using projection uniqueness
masks=[sum(3<<(2*i)for i in S)for S in itertools.combinations(range(n),n-d+1)]
owner={}
for i,w in enumerate(base):
 for u in O[w]:
  for j,k in enumerate(masks):
   key=(j,u&k);assert key not in owner;owner[key]=i
for w,v in O.items():
 if w in inds:continue
 b=sorted({owner[j,u&k]for u in v for j,k in enumerate(masks)if (j,u&k)in owner})
 B.append((w,b))
print(tag,'uniform orbit size',s,'valid orbits',len(O),'base orbits',len(base),'blocker histogram',dict(sorted(collections.Counter(len(b)for _,b in B).items())),flush=True)
K=24
Path(f'orbit-blockers-{tag}.txt').write_text(f'{n} {d} {len(base)} {K}\n'+' '.join(map(str,base))+'\n'+'\n'.join(' '.join(map(str,[w]+b))for w,b in B if len(b)<=K)+'\n')
Path(f'orbit-words-{tag}.txt').write_text(f'{N} {len(O)}\n'+'\n'.join(' '.join(map(str,[w,len(v)]+v))for w,v in O.items())+'\n')
syms=set()
for z in G:
 h=[apply(w,z)for w in range(N)]
 # h normalizes orbit partition iff it maps every orbit onto one full orbit.
 if any(oi[h[M[w]]]!=oi[h[w]]for w in range(N)):continue
 p=tuple(inds[oi[h[w]]]for w in base);syms.add(p)
print('normalizer induced maps',len(syms))
Path(f'orbit-maps-{tag}.txt').write_text(f'{len(syms)} {len(base)}\n'+'\n'.join(' '.join(map(str,p))for p in sorted(syms))+'\n')
