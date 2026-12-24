"""Seek new tight maximal-key deletion bounds before expanding more
16-key states. A proved smaller NO at b-charge-1 forces tight-or-hard
projection, enabling exact first-comparison exclusions."""
import json,sys,collections,os
from projection_bound import below,induced,static
from disk_oracle import normalize,degree_key
from max_deletion_constraints import lb
from forward_lower import same
from backward_contracts import U
U0=U()
for P,k,v,s in json.load(open('combined-upper.json'))+json.load(open(os.environ.get('SELECTION_UPPER_EXTRA_JSON','checkpoint-round19-upper.json'))):U0.insert(tuple(P),k,v,s)
V=[];buckets=collections.defaultdict(list);outprefix=os.environ.get("MISSING_MAX_PREFIX","missing-max")
for fn in sys.argv[1:] or ['prefix-case-33.txt','prefix-case-35.txt']:
 n,k,b,*P=map(int,open(fn).read().split());P=tuple(P);B=below(P)
 for u in range(n):
  if P[u] or k>=n:continue
  S=((1<<n)-1)^(1<<u);Q,j=normalize(induced(P,S),k);charge=int(not B[u]);target=b-charge-1;v=max(lb(Q,j),static(Q,j));up,_=U0.get(Q,j)
  if v>target:print(fn,'max',u,'tight or stronger',v,flush=True);continue
  if up is not None and up<=target:print(fn,'max',u,'known slack',up,flush=True);continue
  key=(target,degree_key(Q,j))
  for i in buckets[key]:
   r=V[i]
   if same(Q,j,tuple(r['P']),r['k']):
    r['refs'].append((fn,u,charge));break
  else:
   i=len(V);buckets[key].append(i);V.append({'P':Q,'k':j,'b':target,'lo':v,'up':up,'refs':[(fn,u,charge)]})
for i,r in enumerate(V):
 P=r['P'];open(f'{outprefix}-{i}.txt','w').write(f'{len(P)} {r["k"]} {r["b"]} '+' '.join(map(str,P))+'\n');print('TARGET',i,r['b'],r['lo'],r['up'],r['refs'],flush=True)
json.dump(V,open(outprefix+'-targets.json','w'),separators=(',',':'))
