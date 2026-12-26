#!/usr/bin/env python3
"""Exact five complete 8-point Wu-flat extension test with ten additional points.
Proof of structured reduction and normalization in agent_wu_mixed_core.md."""
import collections,itertools,json,time
from pathlib import Path
path=Path(__file__).parent
A=[0]+json.load(open(path/'wu50.json')); m=collections.Counter(x^y for x,y in itertools.combinations(A,2))
B=set(x for x in A if sum(m[x^y]>1 for y in A if y!=x)==13)
assert len(B)==40
q=collections.Counter(x^y for x,y in itertools.combinations(B,2));M=set(range(1,1024))-set(q);assert len(M)==348
E=set(x for x in range(1024) if x not in B and all(x^b in M for b in B))
o=min(E);D=sorted(x^o for x in E)
assert len(E)==64 and all(x^y in D for x in D for y in D)
R=set(B); groups=[]
while R:
 x=min(R);S={x}|{y for y in B if q[x^y]==4};groups.append(S);R-=S
V=[{x^min(S) for x in S} for S in groups]
assert all(len(v)==8 and all(x^y in v for x in v for y in v) for v in V)
assert all(v<=set(D) for v in V)
assert all(len(u&v)==1 for u,v in itertools.combinations(V,2))
quot=lambda x:min(x^d for d in D)
Q={quot(x^o) for x in B}|{0}
assert len(Q)==6 and len({x^y for x,y in itertools.combinations(Q,2)})==15 # canonical reps form linear quotient here
H=sorted(M&set(D)); assert len(H)==28
Q_B={quot(min(g)^o) for g in groups}
assert len(Q_B)==5 and 0 not in Q_B
assert set(H)==set(D)-set().union(*V)
assert M==set(H)|{x for x in range(1024) if quot(x) in Q_B}
for x in range(1024):
 if x in B:continue
 qx=quot(x^o)
 new={x^b for b in B}&M
 if qx==0: assert len(new)==40
 elif qx in Q_B: assert len(new)==4 and new<=set(H)
 else:
  i,j=next((i,j) for i,j in itertools.combinations(range(5),2) if quot(min(groups[i])^min(groups[j]))==qx)
  assert new=={x^b for b in groups[i]|groups[j]} and len(new)==16

bits={x:1<<j for j,x in enumerate(H)}; ALL=(1<<28)-1
def mask(S):return sum(bits.get(x,0) for x in set(S))
def dcover(P):return mask(x^y for x,y in itertools.combinations(P,2))
outside=[(x,i,mask(x^b for b in groups[i])) for i,g in enumerate(groups) for x in (set(min(g)^d for d in D)-g)]
assert len(outside)==280 and all(z.bit_count()==4 for x,i,z in outside)
one={z:(x,) for x,i,z in outside};two={}
for (x,i,z),(y,j,w) in itertools.combinations(outside,2):
 two[z|w|(bits.get(x^y,0) if i==j else 0)]=(x,y)
print('D holes',len(H),'one repair masks',len(one),'two repair masks',len(two),flush=True)
def supersets(masks,limit=9):
 # masks <=9 bits; enumerate every submask and remember one repair.
 out={}
 for z,X in masks.items():
  t=z
  while True:
   out[t]=X
   if not t:break
   t=(t-1)&z
 return out
covers1=supersets(one); covers2=supersets(two)
print('repairable deficits',len(covers1),len(covers2),flush=True)
cls=[[min(x^y for y in v) for x in D] for v in V]
idx={x:i for i,x in enumerate(D)}
by0=[[x for x in D if min(x^y for y in V[0])==c] for c in sorted({min(x^y for y in V[0]) for x in D})]
assert len(by0)==8 and 0 in by0[0]
cbit=[{x:1<<sorted(set(row)).index(row[idx[x]]) for x in D} for row in cls]
counts=collections.Counter(); examples={}
def inspect(P,h):
 counts[h,'total']+=1
 miss=ALL^dcover(P); k=miss.bit_count();counts[h,k]+=1
 if h==8:
  if k<=1:examples.setdefault('r2',(P,miss,()))
  if miss in covers1:examples.setdefault('r1s1',(P,miss,covers1[miss]))
  if miss in covers2:examples.setdefault('s2',(P,miss,covers2[miss]))
 else:
  if k==0:examples.setdefault('r1',(P,miss,()))
  if miss in covers1:examples.setdefault('s1',(P,miss,covers1[miss]))
def dfs(P,row,used,dup,h):
 counts[h,'nodes']+=1
 if row==8:
  assert all(m==255 for m in used)
  inspect(P,h);return
 for x in by0[row]:
  b=[cbit[j][x] for j in range(1,5)]
  hit=sum((1<<j) for j,u in enumerate(used) if u&b[j])
  if hit&dup or (h==8 and hit):continue
  # need enough remaining to cover any unhit classes
  nex=[u|v for u,v in zip(used,b)]
  if any(u.bit_count()+(7-row)<8 for u in nex):continue
  dfs(P+[x],row+1,nex,dup|hit,h)
start=time.monotonic()
dfs([0],1,[cbit[j][0] for j in range(1,5)],0,8)
for x in by0[0]:
 if x:
  u=[cbit[j][0]|cbit[j][x] for j in range(1,5)]
  assert all(z.bit_count()==2 for z in u)
  dfs([0,x],1,u,0,9)
print('seconds',time.monotonic()-start,'counts',counts,'examples',examples,flush=True)
# Positive witnesses use direct pair coverage; r pair arbitrary on outside quotient if missing one D direction.
for typ,(P,miss,X) in examples.items():
 C=set(B)|{o^x for x in P}|set(X)
 missing=set(range(1024))-{0}-{x^y for x,y in itertools.combinations(C,2)}
 if typ in ('r1','r1s1'): assert not missing; C.add(next(x for x in range(1024) if x not in C))
 elif typ=='r2':
  x=next(x for x in range(1024) if quot(x^o) not in Q)
  y=x^(next(iter(missing)) if missing else 1)
  assert x!=y and x not in C and y not in C
  C.update((x,y))
 assert len(C)==50 and len({x^y for x,y in itertools.combinations(C,2)})==1023
 print('VERIFIED',typ,sorted(C))
 json.dump(sorted(C),open(path/('agent-wu-mixed-'+typ+'.json'),'w'))

def dfs10(P,row,used,dup,double_row):
 counts[10,'nodes']+=1
 if row==8:
  assert len(P)==10 and all(z==255 for z in used)
  counts[10,'total']+=1
  miss=ALL^dcover(P); counts[10,miss.bit_count()]+=1
  if not miss:
   C=set(B)|{o^x for x in P}
   assert len(C)==50 and len({x^y for x,y in itertools.combinations(C,2)})==1023
   print('VERIFIED pure10',sorted(C));json.dump(sorted(C),open(path/'agent-wu-mixed-pure10.json','w'))
  return
 n=2 if row==double_row else 1
 for group in itertools.combinations(by0[row],n):
  b=[sum(cbit[j][x] for x in group) for j in range(1,5)]
  dd=[d+(u&v).bit_count() for d,u,v in zip(dup,used,b)]
  if max(dd)>2:continue
  nex=[u|v for u,v in zip(used,b)]
  rem=10-len(P)-n
  if any(u.bit_count()+rem<8 for u in nex):continue
  dfs10(P+list(group),row+1,nex,dd,double_row)
start=time.monotonic()
for a,b in itertools.combinations(by0[0][1:],2):
 P=[0,a,b];dfs10(P,1,[sum(cbit[j][x] for x in P) for j in range(1,5)],[0]*4,-1)
for a in by0[0][1:]:
 for row in range(1,8):
  P=[0,a];dfs10(P,1,[sum(cbit[j][x] for x in P) for j in range(1,5)],[0]*4,row)
print('pure10 seconds',time.monotonic()-start,'counts', {str(k):v for k,v in counts.items() if k[0]==10},flush=True)
