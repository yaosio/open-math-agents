# Transfer known exact LP duals through canonical labeling to related marked
# subdivisions of the same cubic core. Candidate proof only; exact replay later.
import sys,json,collections,itertools,random
from pathlib import Path
G=Path(sys.argv[1]).read_text().splitlines();C=json.loads(Path(sys.argv[2]).read_text());known={G[i]:(i,e,m)for i,e,m in C}
U=Path(sys.argv[3]).read_text().splitlines();idx={g:i for i,g in enumerate(U)}
survivor={int(l.split()[0]) for l in Path(sys.argv[4]).read_text().splitlines()}
groups=collections.defaultdict(list);targets={}
for m,c in zip(Path(sys.argv[5]).read_text().splitlines(),Path(sys.argv[6]).read_text().splitlines()):
 core,*marks=map(int,m.split());g,*lab=c.split();lab=list(map(int,lab));i=idx[g]
 if g in known:groups[core].append((marks,lab,known[g]))
 elif i in survivor and i not in targets:targets[i]=(core,marks,lab)
candidates=[i for i,(core,_,_) in targets.items() if groups[core]]
lim=int(sys.argv[7]);rng=random.Random(7129)
if lim and lim<len(candidates):candidates=rng.sample(candidates,lim)
pairs=list(itertools.combinations(range(23),2));pid={p:i for i,p in enumerate(pairs)}
with open(sys.argv[8],'w')as go,open(sys.argv[9],'w')as out:
 for row,i in enumerate(candidates):
  core,marks,lab=targets[i];inv={w:j for j,w in enumerate(lab)}
  ranked=sorted(groups[core],key=lambda s:(len(set(marks)&set(s[0])),s[2][2]),reverse=True)[:4]
  mapped=[]
  for sm,sl,(src,entries,margin) in ranked:
   trans={j:j for j in range(20)}
   for j,m in enumerate(sm):
    if m in marks:trans[20+j]=20+marks.index(m)
   left=[j for j in range(20,23)if j not in trans];right=[j for j in range(20,23)if j not in trans.values()]
   trans.update(zip(left,right))
   e=[]
   for a,c in entries:
    if a==2*len(pairs):e.append([a,c]);continue
    u,v=pairs[a//2];u,v=sorted((inv[trans[sl[u]]],inv[trans[sl[v]]]))
    e.append([2*pid[u,v]+a%2,c])
   mapped.append([src,len(set(marks)&set(sm)),e])
  go.write(U[i]+'\n');out.write(json.dumps([row,i,mapped])+'\n')
print('sample',len(candidates),'same core targets',sum(1 for i,(c,*_) in targets.items()if groups[c]))
