import json,sys,time
from itertools import combinations
from collections import Counter
R=int(sys.argv[1]);K=3*R-50;Hn=R-K;Hmask=(1<<Hn)-1
for i in map(int,sys.argv[2:]):
 l=list(map(int,open(f'q5-{R}profile-reps.txt').read().splitlines()[i].split()));S=l[1:R+1];L=[S.index(x)for x in l[R+1:]];H=[j for j in range(R)if j not in L]
 M=list(map(int,open(f'agent-q5-fourier{R}-all-{i}.out')));pat={}
 for m in M:
  c=sum((1-(m>>j&1))<<k for k,j in enumerate(L));pat.setdefault(c,set()).add(sum((m>>j&1)<<k for k,j in enumerate(H)))
 allowed=set(pat);assert 0 in allowed;spaces={frozenset([0])};out=[]
 pos={c:0 for c in pat};neg={c:0 for c in pat};mx={}
 for c,P in pat.items():
  mx[c]=max(p.bit_count()for p in P)
  for p in P:pos[c]|=p;neg[c]|=Hmask^p
 W={x:2 if j in L else 3 for j,x in enumerate(S)};slack={g:sum(W[x]*W[y]for x,y in combinations(S,2)if x^y==g)-32 for g in range(1,32)}
 st=time.time();count=Counter();rankmax={}
 for r in range(1,6):
  new=set()
  for A in spaces:
   for x in allowed-A:
    B=A|{a^x for a in A}
    if B<=allowed:new.add(frozenset(B))
  spaces=new;count[r,'subspaces']=len(spaces)
  for C in spaces:
   if not all(any(c>>j&1 for c in C)for j in range(K)):continue
   count[r,'support']+=1;loss={g:0 for g in range(1,32)}
   for a,b in combinations(range(K),2):
    if all(((c>>a)^(c>>b))&1==0 for c in C):loss[S[L[a]]^S[L[b]]]+=2
   if any(loss[g]>slack[g]for g in loss):continue
   count[r,'loss']+=1
   k=5-r
   # scalar high incidence bound
   highmax=sum(((1<<k)-(c==0))*mx[c]for c in C);rankmax[r]=max(rankmax.get(r,0),highmax)
   if highmax<7*Hn:continue
   count[r,'scalar']+=1
   # projected high annihilator images, each size 2^d
   imgs={frozenset([0])};opts=[[]for j in H]
   for d in range(0,min(r,3)+1):
    if d:imgs={A|{a^x for a in A}for A in imgs for x in C-A}
    if d<3-k:continue
    for U in imgs:
     allow=Hmask
     for c in C:
      total=(1<<k)-(c==0);p=((1<<(3-d))-(c==0))if c in U else 0
      if p>0:allow &= pos[c]
      if p<total:allow &= neg[c]
     for j in range(Hn):
      if allow>>j&1:opts[j].append(sorted(U))
   if not all(opts):continue
   count[r,'image']+=1
   out.append({'rank':r,'codewords':sorted(C),'highimages':opts})
  print(i,r,{s:n for (a,s),n in count.items()if a==r},'max high incidence',rankmax.get(r,0),'sec',time.time()-st,flush=True)
 json.dump(out,open(f'q5-{R}-lowimages-general-{i}.json','w'))
