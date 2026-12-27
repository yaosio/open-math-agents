import glob
def cases(path,tag):
 d=set()
 for l in open(path):
  s=l.split()
  if len(s)>=6 and s[0]==tag:
   k=tuple(map(int,s[1:6]));assert k not in d;d.add(k)
 return d
for r in (24,19):
 p=f'a50-t10-rank8-W14-r{r}'
 a=cases(p+'-screen3.out','BAD');b=cases(p+'-screen3.out','LIVE')
 audit3=cases(p+'-screen3-audit.log','PASS')|cases(p+'-screen3-resume-audit.log','PASS')
 assert a==audit3
 c=cases(p+'-screen4.out','BAD');d=cases(p+'-screen4-spaces.out','BAD')
 audit4=cases(p+'-screen4-audit.log','PASS')|cases(p+'-screen4-resume-audit.log','PASS')|cases(p+'-screen4-spaces-audit.log','PASS')
 assert not c&d and c|d==audit4==b and not a&b
 keys={(r,int(f.split('-')[-3][1:]),int(f.split('-')[-2][1:]),int(f.split('-')[-1][1:].split('.')[0]),i) for f in glob.glob(p+'-w*-a*-b*.out') for i in range(sum(1 for l in open(f)))}
 assert len(keys)==12075 and keys==a|c|d
 print('PASS complete',r,len(a),len(c),len(d),len(keys))
