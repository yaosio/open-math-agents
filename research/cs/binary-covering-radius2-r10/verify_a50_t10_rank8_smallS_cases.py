from pathlib import Path
from itertools import product
it=iter(map(int,Path('a50-t10-rank8-twosided-max-options.in').read_text().split()));R=next(it);O=[]
for r in range(R):
 g=next(it);M=tuple(next(it)for _ in range(8));D={}
 for k,ga in product(range(11),range(2)):D[k,ga]=[tuple(next(it)for _ in range(8))for _ in range(next(it))]
 O.append((g,M,D))
assert next(it,None)is None
out={}
for l in open('a50-t10-rank8-smallS-screen3.out'):
 t,r,w,idx,*rest=l.split();s=tuple(map(int,(r,w,idx)));assert s not in out;out[s]=t
 if t=='BAD':
  d,*B=map(int,rest);assert len(B)==d
  rel=((1<<s[1])-1)<<(10-s[1]);S={0}
  for x in B+[1023]:
   assert not (x&rel).bit_count()%2;S|={x^a for a in S}
  assert len(S)==1<<(d+1)
expected=set()
for r in [2,3,6,7,9,10]:
 g,M,D=O[r];j=2 if M[2]<=M[3]else 3;K=M[j]
 for w in [4,6,8,10]:
  rel=((1<<w)-1)<<(10-w);X=[0]
  for x in range(1,512):
   if not(x&rel).bit_count()%2 and x not in X:X+=[y^x for y in X]
  assert len(X)==256
  L=[{v[j]for v in D[x.bit_count(),0]}for x in X]
  order=sorted(range(1,256),key=lambda i:len(L[i]))
  for idx,line in enumerate(open(f'a50-t10-rank8-smallS{w}-{K}.out')):
   *P,n=map(int,line.split())
   if all(K-2*sum((p&i).bit_count()%2 for p in P)in L[i]for i in order):expected.add((r,w,idx))
assert set(out)==expected
live={k for k,v in out.items()if v=='LIVE'}
F={}
for l in open('a50-t10-rank8-smallS-screen4.out'):
 t,r,w,idx,*rest=l.split();k=tuple(map(int,(r,w,idx)));assert k not in F;F[k]=t
 assert t=='BAD'
 d,*B=map(int,rest);assert len(B)==d;S={0};rel=((1<<k[1])-1)<<(10-k[1])
 for x in B+[1023]:
  assert not(x&rel).bit_count()%2;S|={x^a for a in S}
 assert len(S)==1<<(d+1)
assert set(F)==live
print('PASS',len(expected),len(live),'all bad after d4')
