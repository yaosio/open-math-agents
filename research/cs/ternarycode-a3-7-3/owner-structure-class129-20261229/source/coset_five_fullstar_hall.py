"""Exact local Hall obstruction for support-five planes with four syndrome
values inside and one outside. Local full positive star forces a neighboring
hole in fixed negative coordinate k, yielding outside >=26 for 100 words.
"""
from coset_five_hole_constraints import *
from itertools import combinations
def dot(a,b):return sum(x*y for x,y in zip(a,b))%3
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
def fullstar(T,s,v,c,all_rules=False):
 ins=[i for i,u in enumerate(T) if dot(v,u)==c]
 if len(ins)!=4:return None
 out=next(i for i in range(5) if i not in ins)
 r=(dot(v,T[out])-c)%3;v=tuple(r*x%3 for x in v)
 H=[P[i] for i in s];H=[tuple((dot(v,w) or 1)*x%3 for x in w) for w in H]
 free=[i for i,w in enumerate(H) if not dot(v,w)];tail=[i for i in range(7) if i not in free]
 assert len(free)==2 and len(tail)==5 and all(dot(v,H[i])==1 for i in tail)
 T0=[sub(u,T[ins[0]]) for u in T]
 Hf=[H[i] for i in free];Ht=[H[i] for i in tail]
 pre={tuple(sum(a*w[j] for a,w in zip(p,Hf))%3 for j in range(3)):p for p in product(range(3),repeat=2)}
 assert len(pre)==9
 def labels(z,inds):
  u=tuple(sum(a*w[j] for a,w in zip(z,Ht))%3 for j in range(3))
  return [pre[sub(T0[i],u)] for i in inds]
 E=[tuple(int(i==j) for i in range(5)) for j in range(5)]
 O=[labels(z,[out])[0]+z for z in E]
 if not all(hd(a,b)>=3 for a,b in combinations(O,2)):
  return dict(out=out,kind='full-star-impossible',hole_lower=26)
 result=[]
 for k in range(5):
  inds=[j for j in range(5) if j!=k];D=[]
  for j in inds:
   z=sub(E[j],E[k]);D.append({p for p in labels(z,ins) if all(hd(p+z,y)>=3 for y in O)})
  for q in range(1,5):
   for I in combinations(range(4),q):
    if len(set().union(*(D[i] for i in I)))<q:
     q0=dict(out=out,kind='hall',k=k,axes=[inds[i] for i in I],domains=[sorted(D[i]) for i in I],hole_lower=26)
     if not all_rules:return q0
     if not any(x['k']==k for x in result):result.append(q0)
 return result if all_rules else None
def cuts(T,s,all_rules=False):
 result=[]
 for v in P:
  if sum(dot(v,P[i])!=0 for i in s)!=5:continue
  for c in range(3):
   q=fullstar(T,s,v,c,all_rules)
   if isinstance(q,list):result.extend(dict(v=v,c=c,**x) for x in q)
   elif q:result.append(dict(v=v,c=c,**q))
 return result
if __name__=='__main__':
 J=json.load(open('/tmp/a373-coset-five-normalization.json'));out=[]
 for i,r in enumerate(J):
  if r['kind']!='live':continue
  T=base+[tuple(r['type'])];s=tuple(r['s']);p=cuts(T,s)
  if p:out.append(dict(i=i,proofs=p))
  if i in (129,146,190):print(i,p)
 print('classes with fullstar obstruction',len(out),'hall',sum(any(q['kind']=='hall' for q in x['proofs']) for x in out))
 json.dump(out,open('/tmp/a373-coset-five-fullstar-hall.json','w'))
