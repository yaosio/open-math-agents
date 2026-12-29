"""Instantiate minimal local obstruction types as prefix-ordered category threshold clauses."""
import json,itertools,time,sys
from collections import Counter,defaultdict
j=json.load(open(sys.argv[1]));cats=j['cats'];slots=j['slots'];D=defaultdict(list)
for k,x,sg in slots:D[k].append(x)
lookup={(tuple(p),u):i for i,(p,u,s,t) in enumerate(cats)}
def unpack(z,k,new):
 sw=6 if new else 5;pw=10 if k==6 else (8 if new else 7);s=[0]*4;p=[[0]*k for _ in range(3)]
 for i in range(3,-1,-1):s[i]=z&((1<<sw)-1);z>>=sw
 for i in range(2,-1,-1):
  a=z&((1<<pw)-1);z>>=pw
  for l in range(k-1,-1,-1):p[i][l]=a%3;a//=3
 return p,s
def ext(p,s,k):
 # all prefix coordinate permutations and independent ternary relabelings, dedup actual row arrays.
 opts=[]
 for col in p:
  u=max(col)+1
  opts.append([tuple(a[x] for x in col) for a in itertools.permutations(range(3),u)])
 P=set()
 for q in itertools.product(*opts):
  for r in itertools.permutations(range(3)):
   P.add(tuple(tuple(q[i][j] for i in r) for j in range(k)))
 U=set()
 for q in itertools.permutations(range(4)):
  U.add(tuple(sum(1<<i for i,c in enumerate(q) if s[c]>>j&1) for j in range(k)))
 return P,U
known=set();counts={}
for k in [3,4,5,6]:
 t=time.monotonic();new=set();per=[]
 for line in open(f'/tmp/a373-local-atlas-{k}.txt' if k!=6 else '/tmp/a373-local-atlas-6-final.txt'):
  p,s=unpack(int(line),k,k>=5)
  P,U=ext(p,s,k);local=set()
  for q in P:
   for r in U:
    ci=[lookup.get((a,b),-1) for a,b in zip(q,r)]
    if -1 in ci:continue
    freq=Counter(ci)
    if any(v>len(D[x]) for x,v in freq.items()):continue
    # Presence threshold for a category with multiplicity v.
    clause=tuple(sorted(D[x][v-1] for x,v in freq.items()))
    local.add(clause)
  per.append(len(local));new|=local
 before=len(new)
 new={q for q in new if not any(s in known for n in range(1,len(q)) for s in itertools.combinations(q,n))}
 known|=new;counts[k]=len(new)
 print(k,'types',len(per),'instantiated',before,'new',len(new),'seconds',round(time.monotonic()-t,3),flush=True)
json.dump(sorted(known),open('/tmp/a373-local-atlas6-clauses.json','w'))
print('total exact local threshold exclusions',len(known),counts,flush=True)
