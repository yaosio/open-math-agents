from pathlib import Path
from collections import defaultdict
from sys import argv
for T in map(int,argv[1:]):
 for f in Path('/tmp').glob(f'a21-zprofile-{T}-*.txt'):
  n=int(f.stem.split('-')[-1]);d=defaultdict(list)
  for l in f.read_text().splitlines():
   a=list(map(int,l.split()));D=[x for x in a if x!=2];m=len(D);q=n-m;E=sum(D)//2;d[m].append((D,q,E))
  for m,ls in sorted(d.items()):
   Path(f'/tmp/a21-t21-kernelprofile-{T}-{n}-{m}.txt').write_text('\n'.join(' '.join(map(str,x[0]))for x in ls)+'\n')
   lo=max(0,min(E-q//2 for _,q,E in ls));hi=max(E for _,q,E in ls);md=max((max(D)if D else 0 for D,_,_ in ls))
   print(T,n,m,lo,hi,md)
