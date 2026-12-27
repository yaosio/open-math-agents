from math import comb
import json,itertools,collections
import a50_mod3_seed_structured_flats as M
D=json.load(open('a50-mod3-seed-U-pop-residues.json'));need=D['need'];P=[list(map(int,l.split()))for l in open('a50-mod3-seed-U-line-pop.out')];sets=collections.defaultdict(set)
for n in P:
 c=[sum(comb(x,2)for x in n)-63]+[sum(n[i]*n[i^q]for i in range(16)if i<i^q)-64 for q in range(1,16)]
 if c[0]<0:continue
 bad={q for q in range(1,16)if c[q]<need[q]-64}
 for a,b in itertools.combinations(range(16),2):
  if bad<={a,b}:sets[a,b].add((c[a],c[b]))
A=json.load(open('a50-order3-seven-holes.json'));B=M.span(M.bb);inv={x:i for i,x in enumerate(B)}
m=[sum(x^d in A for x in A)//2 for d in range(1024)]
proj=[0]*16
for d in range(1,1024):proj[inv[d]>>6]+=m[d]-1
proj=[x%3 for x in proj]
def W(x):return [sum(v*(1-2*M.parity(u&i))for i,v in enumerate(x))%3 for u in range(16)]
for a,b in itertools.combinations(range(16),2):
 for s in (1,2):
  v=proj.copy();v[a]=(v[a]+s)%3;v[b]=(v[b]-s)%3;w=W(v);assert any(x==1 for x in w[1:])
sp={2,3,5,9,13}
for a,b in itertools.combinations(range(16),2):
 ss={(x,y)for x,y in sets[a,b]if (a not in sp or x>=16)and(b not in sp or y>=16)}
 if a==0:assert ss=={(2,16 if b in sp else 12)}
 if a in sp and b in sp:assert ss=={(16,16)}
R=[0]+[(v-1)%3 for v in m[1:]];U=[R[x]for x in B[:64]]
w=[sum(v*(1-2*M.parity(x&y))for x,v in enumerate(U))%3 for y in range(64)]
for k in (0,2,3,5,9,13):
 S=[y for y in M.slopes if M.slopes[y] not in (0,k)]
 assert not any(all((2-2*M.parity(a&y)-2*M.parity(b&y))%3==w[y]for y in S)for a,b in itertools.combinations_with_replacement(range(1,64),2))
print('PASS 120 quotient residue cases; exact allowed mass pairs; 6 × 2016 linear-line residual alternatives')
json.dump([[a,b,sorted(p)]for (a,b),p in sorted(sets.items())],open('a50-mod3-seed-U-line-capacity.json','w'))
