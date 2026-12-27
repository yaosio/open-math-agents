# Import only option-generation definitions, not the slower pilot search.
from pathlib import Path
exec(Path('a50_t10_rank7_joint_screen.py').read_text().split('for t,G in enumerate(groups):')[0])
with open('a50-t10-rank7-joint-options.in','w') as out:
 print(len(roots),file=out)
 for root,(g,F,M) in enumerate(roots):
  print(g,*M,F[0]-20,*F[1:],file=out)
  for k in range(11):
   for ga in [0,1]:
    V=vals(k,ga,root);print(len(V),*(x for v in V for x in v),file=out)
