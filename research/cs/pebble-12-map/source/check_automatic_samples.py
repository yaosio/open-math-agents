# Independent arithmetic audit of all SAT constraints (not Lean proof).
import json,sys,time
from pathlib import Path
p=Path(__file__).resolve().parent.parent
if (p/'data').exists():p=p/'data'
from itertools import islice
def decode(w):
 return tuple(sum((w[i]>>j&1)*2**i for i in range(len(w))) for j in (0,1))
def native(u,v):
 if u<v:return 4*u-1,v-u
 if u>v+1:return u-v,4*v+1
S=set();x=(3,1)
for _ in range(16):S.add(x);x=native(*x)
for file in ['automatic_constraints.json','nfa_constraints.json','msb_constraints.json']:
 D=json.load(open(p/file));count={}
 for k,*words in D:
  count[k]=count.get(k,0)+1;w=decode(words[0])
  if k=='pos':assert w in S
  elif k=='neg':assert w[0]==0 or w[1]==0 or w[0] in (w[1],w[1]+1),(w,k)
  elif k=='imp':assert native(*w)==decode(words[1]),(w,k)
  elif k=='eq':assert w==decode(words[1])
  else:raise ValueError(k)
 print(file,count)
