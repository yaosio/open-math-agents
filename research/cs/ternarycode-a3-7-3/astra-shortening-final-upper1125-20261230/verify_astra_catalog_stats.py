"""Check all supplied catalog/reps word sets, exact marginals, and spectral energies.
This does not certify the published catalog completeness or representative coverage."""
import itertools as I,collections,pathlib
P=pathlib.Path('../scratch-cache/astra-code100-data');W=list(I.product(range(3),repeat=6));D=[[sum(x!=y for x,y in zip(a,b)) for b in W] for a in W]
for m,num in zip(range(13,19),(1533,78,10,3,1,1)):
 a=list(map(int,(P/f's{m}').read_text().split()));assert a[:3]==[num,0,5];at=3
 for _ in range(num):
  assert a[at]==m;v=a[at+1:at+1+m];at+=m+1;assert len(set(v))==m and min(v)>=0 and max(v)<243 and all(D[x][y]>=3 for x,y in I.combinations(v,2))
 assert at==len(a);print('catalog',m,num,'verified')
A=list(map(int,(P/'code38').read_text().split()));assert A[:4]==[1,0,6,38];v=A[4:];assert len(set(v))==38 and all(D[x][y]>=3 for x,y in I.combinations(v,2))
Ms=set();max14=0;energies=[];reps=[tuple(map(int,l.split())) for l in (P/'reps37').read_text().splitlines()];assert len(reps)==len(set(reps))==1719
for c in reps:
 assert len(set(c))==37 and all(0<=x<729 for x in c) and all(D[x][y]>=3 for x,y in I.combinations(c,2));marg=[tuple(sorted(sum(W[x][i]==j for x in c) for j in range(3))) for i in range(6)];Ms.update(marg);max14=max(max14,sum(14 in v for v in marg));k=[160,0,0,-11,4,10,-20];energies.append(sum(k[D[x][y]] for x in c for y in c))
assert Ms=={(10,13,14),(11,12,14),(11,13,13),(12,12,13)} and max14==3 and min(energies)==1696 and max(energies)==2914
print('37 reps exact marginals',sorted(Ms),'max14',max14,'T3 range',min(energies),max(energies))
