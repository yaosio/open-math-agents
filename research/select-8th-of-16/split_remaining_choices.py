"""Split remaining full-size comparison choices into separate exact
child proof targets. Distinct comparison pairs can share the same
subproblem. Hard outcomes are prioritized by the published predictor,
but only checked certificates establish a refutation."""
import os,sys,json,collections,subprocess,csv
from projection_bound import add,static
from disk_oracle import normalize,degree_key
from max_deletion_constraints import lb
from forward_lower import same
from backward_contracts import U
U0=U()
for P,k,v,s in json.load(open('combined-upper.json'))+json.load(open(os.environ['SELECTION_UPPER_EXTRA_JSON'])):U0.insert(tuple(P),k,v,s)
prefix=os.environ.get('SPLIT_PREFIX','split-choice')
n,k,b,*P=map(int,open(sys.argv[1]).read().split());P=tuple(P)
pairs=[tuple(map(int,l.split()[1:])) for l in open(sys.argv[2]) if l[0].isdigit()]
B=[];edges=[];buckets=collections.defaultdict(list)
def put(Q,j):
 key=degree_key(Q,j)
 for i in buckets[key]:
  r=B[i]
  if same(Q,j,tuple(r['P']),r['k']):return i
 i=len(B);buckets[key].append(i)
 v=U0.get(Q,j)[0];lo=max(lb(Q,j),static(Q,j));B.append(dict(P=Q,k=j,b=b-1,lo=lo,up=v));return i
for x,y in pairs:
 A,a=normalize(add(P,x,y),k);C,c=normalize(add(P,y,x),k)
 i,j=put(A,a),put(C,c)
 if B[i]['lo']>b-1 or B[j]['lo']>b-1:continue
 edges.append((i,j,x,y))
with open(prefix+'-features-in.txt','w') as h:
 for i,r in enumerate(B):h.write(f'{i} {len(r["P"])} {r["k"]} {r["b"]} '+' '.join(map(str,r['P']))+'\n')
with open(prefix+'-features-in.txt') as h,open(prefix+'-features.csv','w') as f:subprocess.run(['./target_features'],stdin=h,stdout=f,check=True)
F={int(r['id']):r for r in csv.DictReader(open(prefix+'-features.csv'))}
gap=lambda i:float(F[i]['baseline'])-B[i]['b']
targets=collections.defaultdict(list)
for i,j,x,y in edges:
 good=[e for e in (i,j) if B[e]['up'] is not None and B[e]['up']<=b-1]
 if len(good)==2:print('BOTH YES for',x,y,'constructive candidate',flush=True);continue
 z=j if good==[i] else i if good==[j] else max((i,j),key=gap)
 targets[z].append((x,y,0 if z==i else 1))
for z,refs in sorted(targets.items(),key=lambda x:(-len(x[1]),-gap(x[0]))):
 r=B[z];Q=r['P'];open(f'{prefix}-{z}.txt','w').write(f'{len(Q)} {r["k"]} {r["b"]} '+' '.join(map(str,Q))+'\n')
 print(z,'budget',r['b'],'lo',r['lo'],'up',r['up'],'gap',gap(z),'moves',refs,flush=True)
json.dump({'children':B,'edges':edges,'chosen':targets},open(prefix+'s.json','w'),separators=(',',':'))
