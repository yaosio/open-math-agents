from pathlib import Path
import glob
def read(p,t):
 d=set()
 for l in open(p):
  if l.startswith(t+' '):
   k=tuple(map(int,l.split()[1:6]))
   assert k not in d
   d.add(k)
 return d
P='a50-t10-rank8-W14-r23-'
D=read(P+'full-complete.out','BAD')
for s,t in [('parent3-w10','parent3-w10-last'),('small-pilot','small-pilot-hered')]:
 a=read(P+s+'.out','BAD');b=read(P+s+'.out','LIVE');c=read(P+t+'.out','BAD')
 assert b==c and not a&c and read(P+s+'-audit.log','PASS')==a and read(P+t+'-audit.log','PASS')==c
 assert not D&(a|c);D|=a|c
A=set()
for p in ['full-spaces-w4','w6-first-full','w6-second-full','third-full','final-full']:
 x=read(P+p+'.out','BAD');y=read(P+p+'-audit.log','PASS')
 f=Path(P+p+'-missing-audit.log')
 if f.exists():
  z=read(f,'PASS');assert not y&z;y|=z
 assert x==y and not A&x,(p,len(x),len(y));A|=x
assert A==read(P+'full-complete.out','BAD')
keys={(23,int(p.split('-')[-3][1:]),int(p.split('-')[-2][1:]),int(p.split('-')[-1][1:].split('.')[0]),i)for p in glob.glob(P+'w*-a*-b*.out')for i in range(sum(1 for l in open(p)))}
assert keys==D and len(D)==356054
print('PASS all 356,054 root23 orbits, 32 configurations')
