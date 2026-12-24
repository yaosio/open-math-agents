"""Proof-producing exact small-state search, no imported oracle bounds.
Emits concrete Lean witness code for the verified PackedLedger rules.
The experiment intentionally keeps the same number of labels throughout.
"""
import sys,json,time
from itertools import combinations
from collections import defaultdict
from projection_bound import static,add,below,bits,solved
n=int(sys.argv[1]);k=int(sys.argv[2]);budget=int(sys.argv[3]);full=(1<<n)-1
nodes=[];groups=defaultdict(list);fail=set();seen=0
def degrees(p):
 b=below(p);return tuple((p[i].bit_count(),b[i].bit_count())for i in range(n))
def iso(p,q):
 if p==q:return list(range(n))
 d=degrees(p);e=degrees(q)
 cand=[[j for j in range(n)if d[i]==e[j]]for i in range(n)]
 if any(not a for a in cand):return
 order=sorted(range(n),key=lambda i:len(cand[i]));f=[-1]*n
 def go(z,used):
  if z==n:return True
  i=order[z]
  for j in cand[i]:
   if used>>j&1:continue
   if any(f[u]>=0 and (((p[i]>>u)&1)!=((q[j]>>f[u])&1) or ((p[u]>>i)&1)!=((q[f[u]]>>j)&1))for u in order[:z]):continue
   f[i]=j
   if go(z+1,used|(1<<j)):return True
   f[i]=-1
  return False
 if go(0,0):return f
def key(p):return tuple(sorted(degrees(p)))
def witness(p,b):
 pred=below(p);lower=[];upper=[]
 for l in range(full+1):
  if l.bit_count() not in (k-1,k) or any(pred[i]&~l for i in bits(l)):continue
  if l.bit_count()==k:upper.append(l);continue
  lower.append(l)
  mins=[i for i in bits(full^l)if not pred[i]&~l]
  for e in mins:
   a=l|1<<e
   if len(mins)-1+sum(not(p[i]&a) for i in bits(a))-1>b:return ['key',l,e]
 return ['phi',lower,upper]
def prove(p,b):
 global seen
 if solved(p,k):return
 h=key(p)
 for i in groups[h]:
  q,bb,_=nodes[i]
  if bb<b:continue
  f=iso(p,q)
  if f is not None:return i,f
 if (p,b)in fail:return
 seen+=1
 if static(p,k)>b:rule=witness(p,b)
 elif b==0:rule=['zero']
 else:
  rules={};B=below(p)
  for i,j in combinations(range(n),2):
   if (p[i]|B[i])>>j&1:continue
   a=add(p,i,j);c=add(p,j,i)
   order=[(True,a),(False,c)]
   if static(a,k)<static(c,k):order.reverse()
   for side,q in order:
    ref=prove(q,b-1)
    if ref is not None:
     idx,f=ref;rules[f'{i},{j}']=[side,idx,f];break
   else:fail.add((p,b));return
  rule=['branch',rules]
 idx=len(nodes);nodes.append((p,b,rule));groups[h].append(idx)
 return idx,list(range(n))
t=time.time();r=prove((0,)*n,budget);print('result',r,'nodes',len(nodes),'seen',seen,'sec',time.time()-t)
if r is None:sys.exit(1)
json.dump({'n':n,'k':k,'budget':budget,'root':r[0],'nodes':nodes},open(f'small-formal-{n}-{k}.json','w'))
print('rule types', {tag:sum(r[0]==tag for p,b,r in nodes)for tag in ('zero','key','phi','branch')})
