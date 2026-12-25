"""Export exact two-symbol interval systems for globally optimizing B
after each proposed A placement, rather than annealing both letters."""
from pathlib import Path
from two_insert import cuts
import itertools,random,sys,json
from batch_gap import key
def write(w,a,b,path):
 A=sorted(set(w)-{a,b});B=[x for x in w if x in A];L=len(B);slots=3*(L+1);C,I=cuts(B,A)
 if C is None:return False
 mask=(1<<slots)-1
 def ep(x):return ((x&-x).bit_length()-1,x.bit_length()-1)if x else (1,0)
 rows=[]
 for z in C:
  c,d=ep(z&mask);e,f=ep(z>>slots);rows.append((c,d,e,f))
 rows.sort(key=lambda z:(z[3],z[2],z[0],z[1]))
 counts=[0]*(L+1);g=0
 for x in w:
  if x==a:counts[g]+=1
  elif x!=b:g+=1
 assert max(counts)<=2
 Path(path).write_text(f'{L} {a} {b} {len(rows)}\n'+' '.join(map(str,B))+'\n'+' '.join(map(str,counts))+'\n'+''.join(' '.join(map(str,r))+'\n'for r in rows))
 return True
if __name__=='__main__':
 rng=random.Random(991);limit=int(sys.argv[1]);paths=sys.argv[2:];words=[]
 for p in paths:
  for l in Path(p).read_text().splitlines():
   w=list(map(int,l.split()))
   if len(w)==101:words.append((p,w))
 rng.shuffle(words);seen=set();out=[]
 for src,w in words:
  pairs=list(itertools.combinations(range(1,12),2));rng.shuffle(pairs)
  for a,b in pairs[:2]:
   k=key([v for v in w if v not in(a,b)])
   if k in seen:continue
   seen.add(k);p=f'greedy-b-projection-{len(out)}.txt'
   if write(w,a,b,p):out.append(dict(file=p,source=src,a=a,b=b,word=w))
   if len(out)>=limit:break
  if len(out)>=limit:break
 Path('greedy-b-manifest.json').write_text(json.dumps(out));print('exported',len(out),flush=True)
