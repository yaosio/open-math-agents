"""Convert Z3 SAT tactic DRAT log to standard DRAT; remap original
CNF variables in first-appearance order. External drat-trim must
validate the result against the remapped ORIGINAL CNF. A failure
does not establish verification, regardless of Z3's SAT verdict."""
import sys,gzip
from collections import Counter
p=sys.argv[1];mp={}
with gzip.open(p+'.cnf.gz','rt')as f,open(p+'.mapped.cnf','w')as g:
 g.write(next(f))
 for line in f:
  a=list(map(int,line.split()));b=[]
  for v in a:
   if v==0:b.append(0);continue
   q=abs(v)
   if q not in mp:mp[q]=len(mp)+1
   b.append(mp[q]if v>0 else -mp[q])
  g.write(' '.join(map(str,b))+'\n')
print('mapped vars',len(mp),flush=True)
c=Counter()
with open(p+'.drat')as f,open(p+'.standard.drat','w')as g:
 for line in f:
  if not line.strip():continue
  t=line.split()[0];c[t if not t.lstrip('-').isdigit() else 'add']+=1
  if t in ('i','a'):g.write(line[2:])
  elif t=='d' or t.lstrip('-').isdigit():g.write(line)
  else:raise ValueError(('unsupported proof record',t))
print(c,flush=True)
