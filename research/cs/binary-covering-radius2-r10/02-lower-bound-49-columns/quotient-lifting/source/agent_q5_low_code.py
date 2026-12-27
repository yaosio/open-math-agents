from itertools import combinations
import json
for i in [33,34]:
 l=list(map(int,open('q5-19profile-reps.txt').read().splitlines()[i].split()));S=l[1:20];L=[S.index(x)for x in l[20:]];H=[j for j in range(19)if j not in L]
 M=list(map(int,open(f'agent-q5-fourier19-all-{i}.out')))
 pat={}
 for m in M:
  c=sum((1-((m>>j)&1))<<k for k,j in enumerate(L));pat.setdefault(c,set()).add(sum((m>>j&1)<<k for k,j in enumerate(H)))
 allowed=set(pat); spaces={frozenset([0])};out=[]
 for r in range(1,6):
  new=set()
  for A in spaces:
   for x in allowed-A:
    B=A|{a^x for a in A}
    if B<=allowed:new.add(frozenset(B))
  spaces=new
  feas=[C for C in spaces if all(any(c>>j&1 for c in C)for j in range(7))]
  # Check low repeated directions known from C against collision loss.
  for C in feas:
   loss={g:0 for g in range(1,32)};W={x:2 if j in L else 3 for j,x in enumerate(S)}
   for a,b in combinations(range(7),2):
    if all((c>>a^c>>b)&1==0 for c in C):loss[S[L[a]]^S[L[b]]]+=2
   if any(loss[g]>sum(W[x]*W[y]for x,y in combinations(S,2)if x^y==g)-32 for g in loss):continue
   out.append({'rank':r,'codewords':sorted(C)})
  print(i,'rank',r,'subspaces',len(spaces),'full support',len(feas),'loss ok',sum(x['rank']==r for x in out))
 json.dump(out,open(f'q5-19-lowcodes-{i}.json','w'))
