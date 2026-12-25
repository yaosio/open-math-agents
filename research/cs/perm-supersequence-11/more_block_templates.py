"""Different rare-pivot count templates (six/five) derived from valid
101-letter words and six-defect length100 seeds; exact necessary cuts.
For five copies apply outer-cut bound P2,Q4<=29 (Davies cut lemma)."""
import itertools,json,time,collections
from pathlib import Path
from block_templates import templates,canon,uncanon,screen
paths=['board-3040106-0.txt','board-3057113-0.txt','one-board-3040106-0-101.txt','one-board-3057113-0-101.txt','profile-origin-35.txt']
raw={};kept=collections.Counter()
def add(B,src,piv,typ):
 r=len(B)-1
 if sum(B[0])>100-r-83 or sum(B[-1])>100-r-83:return
 if r==5 and (sum(B[0])+sum(B[1])>29 or sum(B[-1])+sum(B[-2])>29):return
 K=canon(B)
 if K not in raw:raw[K]=(src,piv,typ);kept[r]+=1
for src in paths:
 w=list(map(int,Path(src).read_text().split()))
 for piv in set(w):
  if w.count(piv)!=7:continue
  B,O=templates(w,piv);n=len(B[0])
  for target in (6,5):
   d=7-target
   for rem in itertools.combinations(range(7),d):
    C=[B[0][:]]
    for i in range(7):
     if i in rem:C[-1]=[a+b for a,b in zip(C[-1],B[i+1])]
     else:C.append(B[i+1][:])
    k=100-(len(w)-d)
    loc=[(g,c)for g in range(len(C))for c in range(n)]
    for adds in itertools.combinations_with_replacement(loc,k):
     Q=[row[:]for row in C]
     for g,c in adds:Q[g][c]+=1
     add(Q,src,piv,'reduce pivot to '+str(target))
print('outer-screened unique',len(raw),kept,flush=True);st=time.monotonic()
cheap=[k for k in raw if screen(uncanon(k),0)]
print('length-cut survivors',len(cheap),'seconds',time.monotonic()-st,flush=True)
exact=[k for k in cheap if screen(uncanon(k),1)]
print('frequency-cut survivors',len(exact),'by pivot',collections.Counter(len(k[0])-1 for k in exact),'seconds',time.monotonic()-st,flush=True)
Path('more-block-survivors.json').write_text(json.dumps([{'rows':uncanon(k),'source':raw[k]}for k in exact]))
