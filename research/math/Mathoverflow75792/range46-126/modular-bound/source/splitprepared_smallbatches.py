"""After the shared data olean is checked, split all pair comparisons into
small independent kernel-check modules to limit per-process memory."""
from pathlib import Path
import re
p=Path('intcomplexity/lean/prepared243-modules')
s=(Path('intcomplexity/lean/PreparedPeriodic243B30.lean')).read_text()
a=s.index('set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\nlemma cb1_1');b=s.index('lemma allCosts',a)
pat=r'(?m)^set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\nlemma cb(\d+)_(\d+) :.*\n'
pairs=list(re.finditer(pat,s[a:b]));assert len(pairs)==528
# Small batches, worst a,b near 15–25 are grouped at six; easy cases up to 10.
groups=[];g=[];work=0
for x in pairs:
 aa,bb=map(int,x.groups())
 # cap at ten and lower to six when both rows are in the dense midrange.
 w=2 if 8<=aa<=24 and 8<=bb<=24 else 1
 if work+w>10 and g:groups.append(g);g=[];work=0
 g.append(x);work+=w
if g:groups.append(g)
names=[]
for j,g in enumerate(groups):
 name=f'PreparedBatch{j:02d}';names.append(name)
 body='import Prepared243CommonSplit\nnamespace PackedPeriodic\n'
 for x in g:body+=x[0]
 body+=f'#check cb{g[-1][1]}_{g[-1][2]}\nend PackedPeriodic\n'
 (p/f'{name}.lean').write_text(body)
(p/'Prepared243RootBatched.lean').write_text(''.join(f'import {name}\n' for name in names)+'namespace PackedPeriodic\nopen PackedBounds CyclicThree GroupedMod PeriodicMasked\n'+s[b:])
(p/'batch-list.txt').write_text('\n'.join(names)+'\n')
print('batches',len(names),'total pairs',sum(len(g) for g in groups),'max',max(map(len,groups)))
