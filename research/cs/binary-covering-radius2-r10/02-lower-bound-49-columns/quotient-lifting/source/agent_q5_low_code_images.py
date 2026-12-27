import json
from collections import Counter
for i in [33,34]:
 l=list(map(int,open('q5-19profile-reps.txt').read().splitlines()[i].split()));S=l[1:20];L=[S.index(x)for x in l[20:]];H=[j for j in range(19)if j not in L]
 M=list(map(int,open(f'agent-q5-fourier19-all-{i}.out')));pat={}
 for m in M:
  c=sum((1-((m>>j)&1))<<k for k,j in enumerate(L));pat.setdefault(c,set()).add(sum((m>>j&1)<<k for k,j in enumerate(H)))
 pos={c:0 for c in pat};neg={c:0 for c in pat}
 for c,P in pat.items():
  for p in P:pos[c]|=p;neg[c]|=4095^p
 count=Counter();out=[]
 for D in json.load(open(f'q5-19-lowcodes-{i}.json')):
  C=set(D['codewords']);r=D['rank'];k=5-r;count[r,'start']+=1
  spaces={frozenset([0])};opts=[[]for j in H]
  for d in range(0,min(r,3)+1):
   if d:
    spaces={A|{a^x for a in A}for A in spaces for x in C-A}
   if d<3-k:continue
   for U in spaces:
    allow=4095
    for c in C:
     n=(1<<k)-(c==0);p=((1<<(3-d))-(c==0))if c in U else 0
     if p>0:allow &= pos[c]
     if p<n:allow &= neg[c]
    for j in range(12):
     if allow>>j&1:opts[j].append(sorted(U))
  if all(opts):count[r,'pass']+=1;out.append({'rank':r,'codewords':sorted(C),'highimages':opts})
 print(i,count)
 json.dump(out,open(f'q5-19-lowimages-{i}.json','w'))
