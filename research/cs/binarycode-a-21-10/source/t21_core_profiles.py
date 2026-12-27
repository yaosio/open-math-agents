from pathlib import Path
from collections import defaultdict
from sys import argv
for T in map(int,argv[1:]):
 d=defaultdict(list)
 for f in Path('/tmp').glob(f'a21-zprofile-{T}-*.txt'):
  for l in f.read_text().splitlines():
   a=list(map(int,l.split()));L=a.count(1);D=[x for x in a if x>1];m=len(D);e0=(sum(D)-L+1)//2;e1=min(sum(D)//2,m*(m-1)//2)
   if e0<=e1:d[m].append((L,D,e0,e1))
 for m,ls in sorted(d.items()):
  Path(f'/tmp/a21-t21-coreprofile-{T}-{m}.txt').write_text('\n'.join(' '.join(map(str,[L]+D))for L,D,_,_ in ls)+'\n')
  print(T,m,min(x[2]for x in ls),max(x[3]for x in ls),max(max(x[1])for x in ls))
