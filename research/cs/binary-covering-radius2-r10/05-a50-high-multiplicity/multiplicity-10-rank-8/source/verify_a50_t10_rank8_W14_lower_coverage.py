import glob
from pathlib import Path
def cases(path,tag):
 d=set()
 for l in open(path):
  s=l.split()
  if len(s)>=6 and s[0]==tag:
   k=tuple(map(int,s[1:6]));assert k not in d;d.add(k)
 return d
for r in [24,19,23]:
 p=f'a50-t10-rank8-W14-r{r}'
 if r==23:stages=[('parent3-w10','parent3-w10-last'),('small-pilot','small-pilot-hered')]
 else:stages=[('screen3','screen4')]
 confirmed=set()
 for s,t in stages:
  if not all(Path(p+'-'+x+'-audit.log').exists() for x in (s,t)):continue
  a=cases(p+'-'+s+'.out','BAD')
  b=cases(p+'-'+s+'.out','LIVE')
  c=cases(p+'-'+t+'.out','BAD')
  assert not a&c and c<=b
  aa=cases(p+'-'+s+'-audit.log','PASS')
  cc=cases(p+'-'+t+'-audit.log','PASS')
  assert aa<=a and cc<=c
  confirmed|=aa|cc
 groups=[]
 for f in glob.glob(p+'-w*-a*-b*.out'):
  w,a,b=map(lambda z:int(z[1:]),f.split('-')[-3:-1]+[f.split('-')[-1].split('.')[0]])
  keys={(r,w,a,b,i)for i in range(sum(1 for l in open(f)))}
  if keys and keys<=confirmed:groups.append((w,a,b))
 print(r,'independently covered',len(groups),sorted(groups))
