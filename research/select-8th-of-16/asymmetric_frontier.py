"""Compress all asymmetric exits from the surviving symmetric-prefix DAG
into a graph of possible refutation targets. A vertex cover of this
graph by *proved* NO vertices suffices to exclude all asymmetric exits.
This is a research target list, never a proof by counting or heuristics.
"""
import json,time,collections
from itertools import combinations
from functools import lru_cache
from projection_bound import add,below,bits,induced,static,TABLE
from disk_oracle import normalize,degree_key
from forward_lower import same
from fast_projection import cuts
from max_deletion_constraints import lb
from symmetric_prefix_certificate import eligible_extra
from backward_contracts import U
t0=time.time()
U0=U()
for P,k,v,src in json.load(open('combined-upper.json')):U0.insert(tuple(P),k,v,src)

@lru_cache(maxsize=100000)
def upper(P,k):return U0.get(P,k)[0]
@lru_cache(maxsize=100000)
def lower(P,k):return max(lb(P,k),static(P,k))

def allowed(P,k,b):
 B=below(P);pairs={(i,j) for i,j in combinations(range(len(P)),2) if not((P[i]|B[i])>>j&1)}
 for D,Uu,S,k2,c in cuts(P,k,3):
  if TABLE[S.bit_count()][min(k2,S.bit_count()+1-k2)-1]+c<b:continue
  Q=induced(P,S);v=lb(Q,k2)
  if v+c>b:return set()
  if v+c!=b:continue
  X=sum(1<<i for i in bits(D) if not(P[i]&~Uu));Y=sum(1<<i for i in bits(Uu) if not(B[i]&~D))
  idx={x:i for i,x in enumerate(bits(S))}
  for i,j in list(pairs):
   if (1<<i|1<<j)&S==(1<<i|1<<j):
    x,y=idx[i],idx[j];bad=lb(add(Q,x,y),k2)>v-1 or lb(add(Q,y,x),k2)>v-1
   else:bad=eligible_extra(i,j,D,Uu,S,X,Y)
   if bad:pairs.remove((i,j))
 return pairs

V=[];buckets=collections.defaultdict(list)
def vertex(P,k,b):
 key=(b,degree_key(P,k))
 for i in buckets[key]:
  v=V[i]
  if same(P,k,tuple(v['P']),v['k']):return i
 i=len(V);buckets[key].append(i);lo=lower(P,k);up=upper(P,k)
 V.append({'P':P,'k':k,'b':b,'lb':lo,'ub':up,'hard':lo>b,'easy':up is not None and up<=b})
 return i

E=collections.defaultdict(list);C=collections.Counter();depth=collections.Counter()
for s,r in enumerate(json.load(open('symmetric-prefix-certificate.json'))['nodes']):
 P=tuple(r['P']);k=r['k'];b=r['b']
 if b<=15:continue # all depth13 frontier states are refuted
 if 'direct' in r or lower(P,k)>b or s==40:continue # case40 separately checked
 for i,j in allowed(P,k,b):
  A,a=normalize(add(P,i,j),k);B,c=normalize(add(P,j,i),k)
  if same(A,a,B,c):continue
  C['asymmetric exits']+=1
  x=vertex(A,a,b-1);y=vertex(B,c,b-1)
  if V[x]['hard'] or V[y]['hard']:C['already refuted']+=1;continue
  if V[x]['easy'] and V[y]['easy']:
   print('KNOWN UPPER BOTH',s,i,j,x,y,flush=True)
  E[tuple(sorted((x,y)))].append((s,i,j));depth[28-b]+=1
 print('prefix',s,'depth',28-b,'vertices',len(V),'edges',len(E),'seconds',round(time.time()-t0,2),flush=True)
# Unavailable 'easy' ends force their opposite endpoints. Greedy cover
# otherwise chooses a high-degree vertex with small lower-bound gap.
uncovered=set(E);forced={x for x,y in uncovered if V[y]['easy']}|{y for x,y in uncovered if V[x]['easy']}
assert not any(V[x]['easy'] and V[y]['easy'] for x,y in E), 'potential 28 constructive breakthrough'
chosen=list(sorted(forced))
uncovered={e for e in uncovered if not any(i in forced for i in e)}
while uncovered:
 counts=collections.Counter(x for e in uncovered for x in e if not V[x]['easy'])
 i=max(counts,key=lambda x: (counts[x]/(1+max(0,V[x]['b']-V[x]['lb'])),counts[x],-V[x]['b']))
 chosen.append(i);uncovered={e for e in uncovered if i not in e}
print('counts',dict(C),'unique unresolved edges',len(E),'vertices',len(V),'forced',len(forced),'greedy cover',len(chosen),'depths',dict(depth),flush=True)
for i in chosen[:20]:print('target',i,{k:v for k,v in V[i].items() if k!='P'},'degree',sum(i in e for e in E),flush=True)
json.dump({'vertices':V,'edges':[[x,y,w] for (x,y),w in E.items()],'forced':sorted(forced),'greedy_cover':chosen},open('asymmetric-frontier.json','w'),separators=(',',':'))
