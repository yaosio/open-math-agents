"""Use only verified completed count shards to omit fully refuted
topologies. Any untested/capped topology stays in the solve set."""
from pathlib import Path
import glob,re,json
excluded=set();known={}
for f in glob.glob('functional-causal-count-*.log'):
 a=Path(f).read_text().splitlines()
 if not a or not a[-1].startswith('DONE '):continue
 for l in a:
  if m:=re.match(r'PART (\d+) matches (\d+) coarse (\d+) fine (\d+)',l):
   i,x,c,z=map(int,m.groups());known[i]=(x,c,z)
   if x==c+z:excluded.add(i)
  elif m:=re.match(r'SKIP (\d+) known balanced permutation class',l):excluded.add(int(m[1]))
src=Path('functional-all-n14.txt').open();n,N=map(int,src.readline().split());mp=[]
with Path('functional-all-survivors-n14.txt').open('w')as f:
 print(n,N-len(excluded),file=f)
 for i in range(N):
  h=src.readline();m,k=map(int,h.split());data=[src.readline()for _ in range(m+k+1)]
  if i not in excluded:f.write(h+''.join(data));mp.append(i)
Path('functional-all-survivors-index.json').write_text(json.dumps(mp))
print('original',N,'fully excluded shapes',len(excluded),'remaining shapes',len(mp),'prior count known',len(known),'remaining known representative pairings',sum(x-c-z for x,c,z in known.values()))
