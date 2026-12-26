"""Filter published Betsumiya–Munemasa triply-even code database."""
import re,collections,json
from pathlib import Path
s=Path(__file__).with_name("triply-even-48-matrices.txt").read_text()
M=re.findall(r'<(\d+),\s*(\d+),\s*\[([^\]]*)\]>',s)
assert sum(k=='8' for k,i,g in M)==1910 and sum(k=='9'for k,i,g in M)==1960
for dim in (8,9):
 cnt=collections.Counter();out=[]
 for k,i,g in M:
  if int(k)!=dim:continue
  rows=[int(x,16)for x in g.split(',')];C={0}
  for row in rows:C|={v^row for v in C}
  assert len(C)==1<<dim and (1<<48)-1 in C
  if any(c.bit_count() not in (0,16,24,32,48)for c in C):continue
  cnt['minimum16']+=1
  # row basis all-one last; any complement, since affine relabeling permitted
  bas=[];V={0,(1<<48)-1}
  for row in rows:
   if row not in V:
    bas.append(row);V|={v^row for v in V}
  assert len(bas)==dim-1
  m=collections.Counter(sum(((r>>j)&1)<<h for h,r in enumerate(bas))for j in range(48))
  odd=[v for v,c in m.items()if c%2]
  if 0<len(odd)<16:continue
  cnt['odd>=16 or 0']+=1
  # RM( n-4,n ) dual RM(3,n): odd support orthogonal to each degree<=3 monomial.
  n=dim-1
  if any(sum((v&mask)==mask for v in odd)%2 for mask in range(1<<n)if mask.bit_count()<=3):continue
  cnt['in I^4']+=1
  # f per cell <=8*2^(9-n)
  if max(m.values())>8*(1<<(9-n)):continue
  cnt['cap']+=1
  out.append((int(i),sorted(m.items())))
 print(dim,cnt,flush=True)
 Path(__file__).with_name(f"triply-even-20-28-dim{dim}.json").write_text(json.dumps(out))
