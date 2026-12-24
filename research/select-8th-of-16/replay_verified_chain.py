"""Re-audit the full lower certificate chain from scratch, importing a
source's facts only AFTER independently verifying its full proof DAG.
Unlike trusting checkpoint manifests, this reconstructs an acyclic ledger.
If a proof needs an unavailable fact it is postponed, never assumed.
Published base oracle/forward facts remain explicit external inputs.
"""
import os,json,sqlite3,collections,time,pathlib,hashlib,gzip,sys
os.environ.pop('SELECTION_PREFIX_LOWER_JSON',None)
import verify_no as V
import max_deletion_constraints as M
from disk_oracle import degree_key,normalize
from forward_lower import same
from projection_bound import below,add,solved,bits
from itertools import combinations

def load(p):
 with (gzip.open(p,'rt') if p.endswith('.gz') else open(p))as h:return json.load(h)

def check(d):
 A=d['nodes'];seen=set();active=set()
 def rec(i):
  assert 0<=i<len(A)
  if i in seen:return
  assert i not in active;active.add(i)
  a=A[i];P=tuple(a['P']);k=a['k'];b=a['b'];n=len(P);assert 1<=k<=n
  assert all(not(r>>x&1) and not(r>>n) and all(not(P[y]&~r)for y in bits(r))for x,r in enumerate(P))
  assert b<0 or not solved(P,k)
  if a.get('terminal'):assert V.check_terminal(P,k,b,a['terminal']),('terminal',i,P,k,b)
  else:
   B=below(P);pairs={(x,y)for x,y in combinations(range(n),2)if not((P[x]|B[x])>>y&1)}
   rows={(x,y):(dr,j,w) for x,y,dr,j,*w in a['rejects']};assert len(rows)==len(a['rejects']) and set(rows)==pairs
   tight=[p for p,(dr,j,w)in rows.items()if dr==-1 and not w]
   for (x,y),(dr,j,w)in rows.items():
    if dr==-1 and w:assert V.check_tight(P,k,b,x,y,w),('tight',i,x,y)
   assert V.verify_tight(P,k,b,tight,3),('legacy tight',i)
   for (x,y),(dr,j,w)in rows.items():
    if dr==-1:assert j==-1;continue
    assert dr in (0,1);Q,jk=normalize(add(P,x,y)if dr==0 else add(P,y,x),k);r=A[j];assert r['b']==b-1 and same(Q,jk,tuple(r['P']),r['k']);rec(j)
  active.remove(i);seen.add(i)
 for i in d.get('roots',[d['root']]):rec(i)
 assert len(seen)==len(A)
 return len(seen)

def import_facts(d):
 for r in d['nodes']:
  P,k=normalize(tuple(r['P']),r['k']);v=r['b']+1
  if v>0:M.L[degree_key(P,k)].append((P,k,v))
 # Old cached negatives/bounds are invalid after a monotone import.
 M.lb.cache_clear();V.bound.cache_clear();V.checked_cut.cache_clear()

def main():
 c=sqlite3.connect('file:proof-claims.sqlite?mode=ro',uri=True);files=[f for _,f in c.execute('select id,file from sources order by id')];c.close();N=0;ledger=[];start=time.time();pending=files
 print('REPLAY start',len(files),'proof sources; base buckets',len(M.L),flush=True)
 while pending:
  again=[];progress=0
  for p in pending:
   d=load(p)
   try:n=check(d)
   except (AssertionError,KeyError,IndexError,ValueError)as e:
    again.append(p);print('postpone',p,str(e)[:160],flush=True);continue
   import_facts(d);N+=n;progress+=1
   ledger.append({'file':p,'sha256':hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest(),'nodes':n})
   print('verified',len(ledger),'sources',N,'nodes',p,'sec',round(time.time()-start,2),flush=True)
   json.dump(ledger,open('root-replay-ledger.json','w'),indent=2)
   if pathlib.Path(p).name=='prefix-case-0-no.json':
    r=d['nodes'][d['root']];assert r['P']==[0]*16 and r['k']==8 and r['b']==28
    print('FULL ROOT REPLAY VERIFIED',N,'nodes',len(ledger),'sources; no circular imports; published base assumptions remain',flush=True);return
  if not progress:raise RuntimeError('replay stalled: '+str(again))
  pending=again
 raise RuntimeError('root not in replay')
if __name__=='__main__':main()
