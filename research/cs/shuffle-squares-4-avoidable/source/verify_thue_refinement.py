"""Independent replay: literal subsequence equality, no queue recognizer."""
import json,itertools,sys
from pathlib import Path
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'notes'/'thue-refinement-certificate.json'
d=json.loads(p.read_text());b=d['base']
def thue(n):
 a='0'
 while len(a)<n:a=a.replace('0','A').replace('1','B').replace('2','C').replace('A','012').replace('B','02').replace('C','1')
 return a[:n]
assert b==thue(len(b))
for s,case in d['cases'].items():
 w=b[:case['prefix_length']]
 pos=[i for i,c in enumerate(w) if c==s];K=len(pos)
 masks=[]
 for x in case['witnesses']:
  i,j,m=x['i'],x['j'],x['mask'];assert 0<=i<j<=len(w)
  a=[k for k in range(i,j) if m>>(k-i)&1];c=[k for k in range(i,j) if not(m>>(k-i)&1)]
  assert len(a)==len(c)>0
  assert [w[k] for k in a]==[w[k] for k in c]
  masks.append((a,c))
 checked=0
 for bits in itertools.product(('0','1'),repeat=K-1):
  v=list(w)
  for i,c in zip(pos,('0',*bits)):v[i]=s+c
  assert any([v[k] for k in a]==[v[k] for k in c] for a,c in masks),(s,bits)
  checked+=1
 print(s,len(w),K,checked,len(masks),'all colorings excluded')
assert set(d['cases'])==set('012')
