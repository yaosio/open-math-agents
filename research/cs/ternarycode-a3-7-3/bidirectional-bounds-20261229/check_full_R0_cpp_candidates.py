"""Exact mod9/mod27 checks on full-R0 C++ pair CSP candidates."""
from collections import Counter
import sys,time,json
exec(open('exact_mod9_fourier_profiles.py').read().split('# Independent random actual')[0])
exec('from functools import lru_cache'+open('mod27_trace_budget.py').read().split('from functools import lru_cache')[1].split('for f in sorted')[0])
E3=int(sys.argv[1]);atlas=defaultdict(set)
for l in (P/'balanced-triple-full-marginals.txt').read_text().splitlines():
 a,b,c,x,y,z,g=map(int,l.split());atlas[a,b,c,x,y,z].add(g)
counts=defaultdict(lambda:[0,0,0,0,10**9]);examples=[];cap=False;start=time.monotonic()
for l in (P/f'full-R0-cpp-q-{E3}-candidates.txt').read_text().splitlines():
 if not l.startswith('CANDIDATE '):continue
 v=list(map(int,l.split()[1:]));assert len(v)==31;p=v[:7];f2,goal,q=v[7:10];ids=v[10:];key=tuple(p)+(f2,goal);co=counts[key];co[0]+=1
 pm=[dec(x) for x in ids];single=[None]*7
 for (i,j),n in zip(E,pm):single[i]=n.sum(1);single[j]=n.sum(0)
 cs=[sorted(atlas[tuple([p[i] for i in t]+[ids[I[e]] for e in combinations(t,2)])]) for t in T];M=1
 for a in cs:M*=len(a)
 if M>1000000:cap=True;print('CUBIC CAP',p,f2,goal,M,flush=True);continue
 cub=np.asarray(list(product(*cs)),np.int16);co[1]+=len(cub);x,y=residue(single,pm,cub);vals=np.sum((N[x,y]-1)//3,axis=1);co[4]=min(co[4],int(vals.min()));ok=np.flatnonzero(vals<=goal);co[2]+=len(ok)
 for k in ok:
  xx,yy=x[k],y[k];lower=int(vals[k]);slack=goal-lower;extra=0
  for o in range(7):
   target=(100-3*sum(int(single[i][0]) for i in range(7) if i!=o)+9*sum(int(n[0,0]) for (i,j),n in zip(E,pm) if o not in (i,j)))%27;dp={0:0}
   for i in range(32*o,32*(o+1)):
    nd={}
    for r,c in dp.items():
     for u,v in options(int(xx[i]),int(yy[i]),slack):
      if c+v<=slack:rr=(r+u)%27;nd[rr]=min(nd.get(rr,999),c+v)
    dp=nd
   extra+=dp.get(target,999)
   if extra>slack:break
  if extra<=slack:
   co[3]+=1
   if len(examples)<10000:examples.append((key,ids,cub[k].tolist(),lower,extra))
 if time.monotonic()-start>120:cap=True;break
for key,co in sorted(counts.items()):print(key,'pair arrays',co[0],'cubic',co[1],'mod9',co[2],'trace',co[3],'min9',co[4])
print('TOTAL',len(counts),'profiles',sum(v[0] for v in counts.values()),'arrays',sum(v[3] for v in counts.values()),'survive trace','capped',cap,'time',time.monotonic()-start)
(P/f'full-R0-cpp-q-{E3}-mod27.json').write_text(json.dumps({'counts':[(k,v) for k,v in counts.items()],'capped':cap,'examples':examples}))
