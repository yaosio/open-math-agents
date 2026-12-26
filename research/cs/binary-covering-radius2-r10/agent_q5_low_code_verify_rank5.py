import json
from collections import Counter
for i in [33,34]:
 p=list(map(int,open('q5-19profile-reps.txt').read().splitlines()[i].split()));S=p[1:20];L=[S.index(x)for x in p[20:]];H=[j for j in range(19)if j not in L]
 M=list(map(int,open(f'agent-q5-fourier19-all-{i}.out')));mx={}
 for m in M:
  c=sum((1-(m>>j&1))<<k for k,j in enumerate(L));h=sum(m>>j&1 for j in H);mx[c]=max(mx.get(c,0),h)
 assert 0 in mx
 count=Counter();maxrank5=0
 for D in json.load(open(f'q5-19-lowimages-{i}.json')):
  r=D['rank'];b=sum(((1<<(5-r))-(c==0))*mx[c]for c in D['codewords']);count[r,'start']+=1
  if r==5:maxrank5=max(maxrank5,b)
  if b>=84:count[r,'pass']+=1
 assert not count[5,'pass']
 print(i,'rank5 max total high incidence',maxrank5,'required84', 'counts',sorted(count.items()))
