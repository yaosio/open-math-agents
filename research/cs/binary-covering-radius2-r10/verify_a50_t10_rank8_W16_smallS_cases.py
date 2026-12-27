from pathlib import Path
from itertools import product
it=iter(map(int,Path('a50-t10-rank8-twosided-max-options.in').read_text().split()));R=next(it);O=[]
for r in range(R):
 g=next(it);M=tuple(next(it)for _ in range(8));D={}
 for k,ga in product(range(11),range(2)):D[k,ga]=[tuple(next(it)for _ in range(8))for _ in range(next(it))]
 O.append((g,M,D))
def read(f):
 out={}
 for l in open(f):
  t,r,w,idx,*rest=l.split();s=tuple(map(int,(r,w,idx)));assert s not in out;out[s]=t
  if t=='BAD':
   d,*B=map(int,rest);assert len(B)==d;rel=((1<<s[1])-1)<<(10-s[1]);S={0}
   for x in B+[1023]:
    assert not(x&rel).bit_count()%2;S|={x^a for a in S}
   assert len(S)==1<<(d+1)
 return out
for h,roots,prefix in [(0,[45,46,47],'a50-t10-rank8-W16-highG'),(1,[42],'a50-t10-rank8-W16-h1small')]:
 out=read(prefix+'-screen3.out');expected=set()
 for r in roots:
  g,M,D=O[r];j=2+4*h if M[2+4*h]<=M[3+4*h] else 3+4*h;K=M[j]
  for w in [4,6,8,10]:
   if h and w not in [8,10]:continue
   rel=((1<<w)-1)<<(10-w);X=[0]
   for x in range(1,512):
    if not(x&rel).bit_count()%2 and x not in X:X+=[y^x for y in X]
   L=[{v[j]for v in D[x.bit_count(),0]}for x in X];order=sorted(range(1,256),key=lambda i:len(L[i]))
   for idx,l in enumerate(open(f'a50-t10-rank8-{"h1" if h else ""}smallS{w}-{K}.out')):
    *P,n=map(int,l.split())
    if all(K-2*sum((p&i).bit_count()%2 for p in P)in L[i]for i in order):expected.add((r,w,idx))
 assert set(out)==expected
 live={k for k,v in out.items()if v=='LIVE'}
 if not h:
  F=read(prefix+'-screen4.out');assert set(F)==live and all(v=='BAD'for v in F.values())
 else:assert not live
 print('PASS',h,len(expected),len(live))
