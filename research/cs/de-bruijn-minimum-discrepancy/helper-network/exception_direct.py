"""Census of remaining exceptional forced sources that attach directly
to the now connected free network with correct fixed depth gap."""
from roots_global import *
from collections import Counter
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent/'core'))
from db_A_pair_gadget import decode
def solve(N,pa,pb):
 bad,RK,exc,R=go(N,pa,pb);st=time.monotonic();colors={}
 def add(h):
  h=tuple(h);k=key(h);g=(sum(h)-N)%5
  if k in colors:assert colors[k]==g
  colors[k]=g
 for h in R:add(h)
 for n in ['root-connect-paths','halo-bridges']:
  for Q in json.load(open(f'{n}-{N}.json')):
   for h in Q:add(h)
 core=json.load(open(f'core/dbsymbolic-core-{N}-5.json'))
 covered={key(tuple(decode(int(s),N)))for s in core['next']}
 for C in json.load(open(f'core-forced-contacts-{N}.json')):
  for h in C['path']:add(h)
  for w,z,v,zz in C['nonstar chain']:
   if not free(tuple(w)):covered.add(key(tuple(w)))
 exc=set(exc)-covered
 hits=[];miss=[];nofree=[]
 for d in sorted(exc):
  w=[0]
  for x in d[1:]:w.append((w[-1]-x)%5)
  w=tuple(w);ok=False;anyfree=False
  for i,x in enumerate(w):
   for y in range(5):
    if y==x:continue
    u=w[:i]+(y,)+w[i+1:]
    if not free(u):continue
    anyfree=True;k=key(u)
    if colors.get(k)==(y-x)%5:
     hits.append((d,w,u));ok=True;break
   if ok:break
  if not ok:miss.append(d)
  if not anyfree:nofree.append(d)
 print(N,'uncovered exceptions',len(exc),'direct',len(hits),'miss',len(miss),'no free neighbor',len(nofree),'sec',round(time.monotonic()-st,3),flush=True)
 print('miss supports',Counter(sum(x!=0 for x in d)for d in miss),'uncovered nofree',nofree[:4],flush=True)
 json.dump({'miss':[list(x)for x in miss],'direct':hits},open(f'exception-direct-{N}.json','w'))
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):solve(n,pa,pb)
