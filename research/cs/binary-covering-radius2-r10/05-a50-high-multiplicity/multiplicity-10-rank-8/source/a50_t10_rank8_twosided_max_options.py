from itertools import product
from pathlib import Path
roots=[]
def opts(X,F,G):
 a=F*F+G*G-2*X*X-76;b=F*F-G*G-2*X*X-16
 if a%4 or b%4 or (F-2*X+G)%2 or(F-2*X-G)%2:return None
 return (a//4,b//4,(F-2*X+G)//2,(F-2*X-G)//2)
def split(a,b):
 if any((x+y)%2 for x,y in zip(a,b)):return None
 return tuple((x+y)//2 for x,y in zip(a,b))+tuple((x-y)//2 for x,y in zip(a,b))
for W in [12,14,16]: # lower root types independently excluded
 gh=int(W%4==0)
 for G0 in range(6,15,2):
  gg=int(G0%4==0);Q=(G0*G0-48)//2
  M=(56+Q//2,47-Q//2,(30+G0)//2,(30-G0)//2)
  for G1 in range(-G0,G0+1,2):
   if G0==6 and gh:continue
   if G1%4!=(0 if gg^gh else 2):continue
   a=opts(10,W,G1)
   if a is None:continue
   s=split(M,a)
   if s is None or min(s)<0:continue
   roots.append((W,G0,G1,gh,gg,s))
print('roots',len(roots));print(*roots,sep='\n')
with open('a50-t10-rank8-twosided-max-options.in','w')as o:
 print(len(roots),file=o)
 for r,(W,G0,G1,gh,gg,M) in enumerate(roots):
  print(gh,*M,file=o)
  for k in range(11):
   X=10-2*k
   for ga in [0,1]:
    p=[]
    for d in (0,1):
     V=set()
     for F,G in product(range(-16,17,2),range(-G0,G0+1,2)):
      g=ga^(gh*d)
      if F%4!=(0 if g else 2)or G%4!=(0 if g^gg else 2):continue
      a=opts(X,F,G)
      if a is not None:V.add(a)
     p.append(V)
    L=set()
    for a,b in product(*p):
     s=split(a,b)
     if s is not None and all(abs(x)<=m and (x-m)%2==0 for x,m in zip(s,M)):L.add(s)
    print(len(L),*(x for s in sorted(L)for x in s),file=o)
Path('a50-t10-rank8-twosided-max-roots.txt').write_text('\n'.join(str(r)for r in roots)+'\n')
