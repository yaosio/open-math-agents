from itertools import combinations
from collections import Counter
import re,json
out=[]
for ln in open('agent-q5-support14.log'):
 m=re.search(r'rep (\d+) orbit \d+ support ([0-9,]+)',ln)
 if not m:continue
 r=int(m[1]);T=set(map(int,m[2].strip(',').split(',')));S=sorted(set(range(32))-T)
 pairs={g:[(i,j)for i,j in combinations(S,2)if i^j==g]for g in range(1,32)}
 assert min(map(len,pairs.values()))>=4
 good=[];best=999
 for L in combinations(S,4):
  L=set(L)
  def pval(g):return sum((3-(i in L))*(3-(j in L))for i,j in pairs[g])
  miss=sum(max(0,32-pval(g))for g in pairs)
  best=min(best,miss)
  if miss==0:good.append(sorted(L))
 print('rep',r,'best unavoidable miss',best,'feasible profiles',len(good),'support',S,'sample',good[:2])
 for L in good:out.append({'rep':r,'support':S,'low':L})
json.dump(out,open('q5-18profiles.json','w'),indent=2)
