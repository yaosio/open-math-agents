import re,json
from pathlib import Path
src=Path('GlobalExactClaims.lean').read_text()
blocks=[int(x,0)for x in re.findall(r'\.leaf (0x[0-9a-f]+|0)',src)]
idx=json.load(open('global-exact-index.json'))['nodes']
prof=json.load(open('exact-cover-node-profile.json'))
assert len(idx)==len(prof)
with open('interval-full-input.txt','w') as f:
 for (sid,id,j),(n,k,b,rule,g) in zip(idx,prof):
  if rule!='grouped':continue
  w=(blocks[j//256]>>(144*(j%256)))&((1<<144)-1)
  assert w>>120&31==n and (w>>125&31)==k-1 and (w>>130&31)==b
  p=[];off=0
  for i in range(15):
   r=(w>>off)&((1<<(15-i))-1);p.append(r<<(i+1));off+=15-i
  p.append(0);assert not any(p[n:])
  print(sid,id,n,k,b,g,*p[:n],file=f)
