#!/usr/bin/env python3
import itertools,collections,math,json,time
# All 7-point support classes up to translations/basis: contains 0 & basis of 4.
def pair_classes(S):
 cls=collections.defaultdict(list)
 for i,j in itertools.combinations(range(len(S)),2):cls[S[i]^S[j]].append((i,j))
 return cls
def possible(S,cls):
 n=len(S);edges=[es[0] for es in cls.values() if len(es)==1]
 # m_i positive, total50. Pairwise unique constraints enable exact forward bound.
 nb=[set() for _ in S]
 for i,j in edges:nb[i].add(j);nb[j].add(i)
 order=sorted(range(n),key=lambda i:-len(nb[i]))
 m=[0]*n;out=[];nodes=0
 def rec(k,left):
  nonlocal nodes;nodes+=1
  if k==n:
   if left:return
   if sum(x*(x-1)//2 for x in m)<63:return
   if all(sum(m[i]*m[j] for i,j in es)>=64 for es in cls.values()):out.append(tuple(m))
   return
  i=order[k];rem=order[k+1:]
  lb=max([1]+[(64+m[j]-1)//m[j] for j in nb[i] if m[j]])
  for x in range(lb,left-len(rem)+1):
   m[i]=x;low={j:max([1]+[(64+m[h]-1)//m[h] for h in nb[j] if m[h]]) for j in rem}
   # disjoint remaining unique edges lower sum bound; use maximal matching greedily
   extra=0;used=set()
   for a in rem:
    if a in used:continue
    for b in nb[a]:
     if b in low and b not in used:
      extra+=max(0,16-low[a]-low[b]);used|={a,b};break
   if sum(low.values())+extra<=left-x:rec(k+1,left-x)
  m[i]=0
 rec(0,50);return out,nodes
if __name__=='__main__':
 t=time.time();hist=collections.Counter();cases=[];tot=0
 for ext in itertools.combinations([x for x in range(1,16) if x not in [1,2,4,8]],2):
  S=[0,1,2,4,8]+list(ext);cls=pair_classes(S)
  if len(cls)!=15:continue
  h=tuple(sorted(collections.Counter(map(len,cls.values())).items()));hist[h]+=1
  out,nodes=possible(S,cls);tot+=nodes
  print(S,'multiplicity',h,'feasible',len(out),'nodes',nodes,flush=True)
  if out:cases.append((S,out));print('first',out[:5],flush=True)
 json.dump(cases,open('radius2/agent-seven-quotient-feasible.json','w'))
 print('summary',hist,'feasible cases',len(cases),'total vectors',sum(len(o) for _,o in cases),'nodes',tot,'secs',time.time()-t,flush=True)
