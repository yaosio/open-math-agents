"""Audit published mixed code catalogues from https://users.aalto.fi/~pat/23.html.
Input files named a373-mixed-catalog-B-T-M.txt. Completeness is a published
catalogue assumption; only validity and projection statistics are replayed.
"""
import itertools, collections, pathlib,sys
for fn in sorted(pathlib.Path(sys.argv[1] if len(sys.argv)>1 else '/tmp').glob('a373-mixed-catalog-*.txt')):
 a=list(map(int,fn.read_text().split()));n,b,t=a[:3];m=a[3];Q=2**b*3**t;codes=[]
 assert len(a)==3+n*(m+1)
 def decode(i):
  s=[]
  for q in [3]*t+[2]*b:s.append(i%q);i//=q
  return s
 words=[decode(i) for i in range(Q)]
 bad=[sum(1<<j for j,v in enumerate(words) if sum(x!=y for x,y in zip(u,v))<3) for u in words]
 hist=collections.Counter();profiles=collections.Counter();max_proj={}
 for k in range(n):
  start=3+k*(m+1);assert a[start]==m;c=tuple(a[start+1:start+m+1]);assert len(set(c))==m and min(c)>=0 and max(c)<Q
  mask=0
  for i in c:
   assert not (mask&bad[i]);mask|=1<<i
  codes.append(c)
  for h in range(1,b+1):
   mx=max(max(collections.Counter(tuple(words[i][j] for j in axes) for i in c).values()) for axes in itertools.combinations(range(t,t+b),h))
   max_proj[h]=max(max_proj.get(h,0),mx)
  p=tuple(sorted(collections.Counter(i//(3**t) for i in c).values(),reverse=True))
  hist[p[0]]+=1;profiles[p]+=1
 assert len(set(codes))==n
 print(fn.name,'codes',n,'max projection',max_proj,'corner histogram',dict(sorted(hist.items())), 'profiles',len(profiles),flush=True)
