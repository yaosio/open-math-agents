# Independent check: use explicit full ten-bit pair contributions compressed
# by orbit representative. Recompute partial masks and independent capacity
# upper bounds; no incremental overlap counters from the C++ checker.
import json,itertools as it,time
Q=json.load(open('a50-order3-profile-orbits.json'))
P=Q['P']; F=(0,1,2,4,8)
def rot(x):
 return sum((0,2,3,1)[x>>(2*i)&3]<<(2*i) for i in range(3))
def orb(x):return (x,rot(x),rot(rot(x)))
def line(x):return min(orb(x))
def xor_sets(a,b):return {x^y for x in a for y in b}
def pmask(xs):return sum(1<<x for x in set(xs))
for cid,cl in enumerate(Q['classes'][:2]):
 profile=cl['rep']; act=[i for i,x in enumerate(profile) if x];n=len(act)
 doubles=[i for i in act if profile[i]==2]
 patterns=[]
 if cid==0:
  for ds in it.permutations((13,14,15)):
   patterns.append(dict(zip(doubles,ds)))
 else:
  for extra in doubles:
   for v in range(1,16):
    d=dict(zip([i for i in doubles if i!=extra],(7,11,13,14,15)));d[extra]=v;patterns.append(d)
 for pi,ds in enumerate(patterns):
  cand={i:sorted({tuple(sorted(x^v for v in ((0,) if profile[i]==1 else (0,ds[i]) if profile[i]==2 else (0,7,11)))) for x in range(16)}) for i in act}
  # list every underlying potential contribution; assignment gives a distinct set
  # but count bounds are based on every represented input pair.
  cap=[0]*21;local={};cross={};targets={}
  for i in act:
   p=P[i];m=profile[i];cap[i]+=5*m+m*(m-1)//2+1
   local[i]=[pmask(xor_sets(c,F)|{0}|{x^y for x,y in it.combinations(c,2)}) for c in cand[i]]
  for i,j in it.combinations(act,2):
   # derive by explicit adding three nonfixed orbit elements
   ts=tuple(sorted({P.index(line(x^y)) for x in orb(P[i]) for y in orb(P[j])}))
   assert len(ts)==3
   targets[i,j]=targets[j,i]=ts
   for t in ts:cap[t]+=profile[i]*profile[j]
   cross[i,j]=[[pmask(xor_sets(a,b)) for b in cand[j]] for a in cand[i]]
   cross[j,i]=list(map(list,zip(*cross[i,j])))
  assert min(cap)>=16
  def trial(assign,i,k,covered,left):
   v=covered.copy();rem=left.copy()
   v[i]|=local[i][k];rem[i]-=5*profile[i]+profile[i]*(profile[i]-1)//2+1
   for j,b in assign.items():
    mask=cross[i,j][k][b]
    for t in targets[i,j]:
     v[t]|=mask;rem[t]-=profile[i]*profile[j]
   return (v,rem) if all(x.bit_count()+r>=16 for x,r in zip(v,rem)) else None
  nodes=[0]
  def run(ass,covered,left,dom):
   nodes[0]+=1
   if not dom:return all(x==65535 for x in covered)
   choices=[]
   for i,old in dom.items():
    tmp=[(k,s) for k in old if (s:=trial(ass,i,k,covered,left)) is not None]
    if not tmp:return False
    choices.append((len(tmp),-profile[i],i,tmp))
   _,_,i,opts=min(choices,key=lambda v:v[:3])
   d={j:[k for k,_ in t] for _,_,j,t in choices if j!=i}
   # Reverse the tie order of concrete translations, independently.
   for k,(v,r) in reversed(opts):
    ass[i]=k
    if run(ass,v,r,d):return True
    del ass[i]
   return False
  assert not run({},[0]*21,cap,{i:list(range(len(cand[i]))) for i in act})
  print(cid,pi,'NO',nodes[0],flush=True)
 print('PASS class',cid,len(patterns),'patterns',flush=True)
