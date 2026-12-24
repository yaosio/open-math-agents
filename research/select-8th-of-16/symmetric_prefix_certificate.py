"""Certificate for the restricted claim: no 28-comparison selection
algorithm can have a first 16-comparison prefix whose two reduced child
states are isomorphic (possibly order-dual) at every query.
External inputs: verified forward lower records, published small-state
values, audited symmetric transfers, general Lean projection lemmas.
"""
import json,collections,time
from itertools import combinations
from projection_bound import add,below,bits,induced,static,solved,TABLE
from disk_oracle import normalize,degree_key
from fast_projection import cuts
from max_deletion_constraints import lb
from forward_lower import same

def symmetric_moves(P,k):
 B=below(P);moves={}
 for i,j in combinations(range(len(P)),2):
  if (P[i]|B[i])>>j&1:continue
  A,a=normalize(add(P,i,j),k);C,c=normalize(add(P,j,i),k)
  if same(A,a,C,c):moves[i,j]=(A,a)
 return moves

def eligible_extra(i,j,D,U,S,X,Y):
 m=(1<<i)|(1<<j)
 if m&S==m:return False
 if m&D==m:return m&X!=m
 if m&U==m:return m&Y!=m
 if m&D and m&U:return True
 if m&D:return not(m&X)
 if m&U:return not(m&Y)
 return False

def cut_data(P,D,U,k):
 n=len(P);B=below(P);full=(1<<n)-1
 assert D&U==0 and not((D|U)&~full)
 assert all(not(B[x]&~D) for x in bits(D))
 assert all(not(P[x]&~U) for x in bits(U))
 S=full^(D|U);k2=k-D.bit_count();assert 1<=k2<=S.bit_count()
 X=sum(1<<i for i in bits(D) if not(P[i]&~U))
 Y=sum(1<<i for i in bits(U) if not(B[i]&~D))
 c=X.bit_count()+Y.bit_count();return S,k2,X,Y,c,induced(P,S)

def classify(P,k,b,M=2):
 if static(P,k)>b:return ('static',static(P,k)),{},{}
 if lb(P,k)>b:return ('known',lb(P,k)),{},{}
 moves=symmetric_moves(P,k);excluded={}
 for D,U,S,k2,c in cuts(P,k,M):
  if TABLE[S.bit_count()][min(k2,S.bit_count()+1-k2)-1]+c<b:continue
  Q=induced(P,S);v=lb(Q,k2)
  if v+c>b:return ('direct',D,U,c,v),{},{}
  if v+c!=b:continue
  X=sum(1<<i for i in bits(D) if not(P[i]&~U))
  Y=sum(1<<i for i in bits(U) if not(below(P)[i]&~D))
  index={x:i for i,x in enumerate(bits(S))}
  for i,j in list(moves):
   m=(1<<i)|(1<<j);reason=None
   if m&S==m:
    x,y=index[i],index[j]
    h=lb(add(Q,x,y),k2)
    if h>v-1:reason=('retained',D,U,c,v,0,h)
    else:
     h=lb(add(Q,y,x),k2)
     if h>v-1:reason=('retained',D,U,c,v,1,h)
   elif eligible_extra(i,j,D,U,S,X,Y):reason=('extra',D,U,c,v)
   if reason:
    excluded[i,j]=reason;del moves[i,j]
 return None,moves,excluded

def generate():
 root=((0,)*16,8,28);nodes=[];buckets=collections.defaultdict(list);Q=[]
 def put(P,k,b):
  key=(b,degree_key(P,k))
  for x in buckets[key]:
   R=nodes[x]
   if same(P,k,tuple(R['P']),R['k']):return x
  idx=len(nodes);buckets[key].append(idx);nodes.append({'P':P,'k':k,'b':b});Q.append(idx);return idx
 put(*root)
 for idx in Q:
  node=nodes[idx];P=tuple(node['P']);k=node['k'];b=node['b']
  assert not solved(P,k)
  direct,moves,excluded=classify(P,k,b)
  if direct:node['direct']=direct;continue
  node['excluded']=[[i,j,r] for (i,j),r in sorted(excluded.items())]
  node['admitted']=[[i,j,put(A,a,b-1)] for (i,j),(A,a) in sorted(moves.items())]
  assert b>=13 or not moves,('symmetric survived beyond 15',idx,b)
  if b==13:assert not moves
 json.dump({'root':0,'nodes':nodes},open('symmetric-prefix-certificate.json','w'),separators=(',',':'))
 return nodes

def verify(path):
 D=json.load(open(path));nodes=D['nodes'];root=nodes[D['root']];assert tuple(root['P'])==(0,)*16 and root['k']==8 and root['b']==28
 visited=set();C=collections.Counter()
 def rec(idx):
  if idx in visited:return
  r=nodes[idx];P=tuple(r['P']);k=r['k'];b=r['b'];assert b>=13 and not solved(P,k)
  visited.add(idx)
  if 'direct' in r:
   w=r['direct'];C['direct contradictions']+=1
   if w[0]=='static':assert static(P,k)>=w[1]>b
   elif w[0]=='known':assert lb(P,k)>=w[1]>b
   else:
    _,D,U,c,v=w;S,k2,X,Y,cc,Q=cut_data(P,D,U,k)
    assert c==cc and lb(Q,k2)>=v and v+c>b
   return
  allmoves=symmetric_moves(P,k);E={(i,j):w for i,j,w in r['excluded']};A={(i,j):z for i,j,z in r['admitted']}
  assert set(E).isdisjoint(A) and set(E)|set(A)==set(allmoves)
  for (i,j),w in E.items():
   C['excluded symmetric moves']+=1
   typ,D,U,c,v,*rest=w;S,k2,X,Y,cc,Q=cut_data(P,D,U,k)
   assert c==cc and v+c==b and lb(Q,k2)>=v
   if typ=='extra':assert eligible_extra(i,j,D,U,S,X,Y)
   elif typ=='retained':
    assert S>>i&1 and S>>j&1
    x=list(bits(S)).index(i);y=list(bits(S)).index(j)
    direction,h=rest
    if direction:x,y=y,x
    assert lb(add(Q,x,y),k2)>=h>v-1
   else:raise AssertionError
  for (i,j),idx2 in A.items():
   assert b>13
   child=nodes[idx2];Q,k2=allmoves[i,j]
   assert child['b']==b-1 and same(Q,k2,tuple(child['P']),child['k'])
   C['admitted moves']+=1;rec(idx2)
  if b==13:C['last depth states']+=1
 rec(D['root']);assert len(visited)==len(nodes)
 print('VERIFIED restricted symmetric prefix certificate',len(nodes),'states',dict(C))
if __name__=='__main__':
 t=time.time();generate();verify('symmetric-prefix-certificate.json');print('seconds',round(time.time()-t,2))
