from math import comb
import a50_mod3_seed_structured_flats as M,json,itertools
A=json.load(open('a50-order3-seven-holes.json'));R=[0]+[(sum(x^d in A for x in A)//2-1)%3 for d in range(1,1024)];U=M.span(M.bb[:6]);S=sorted(set(U)-{0});R0=R.copy()
P=[list(map(int,l.split()))for l in open('a50-mod3-seed-U-pop-audit.out')]
assert len(P)==36 and all(sum(comb(x,2)for x in p)==65 for p in P)
for x in U:R0[x]=0
W=[sum(v*(1-2*M.parity(u&x))for x,v in enumerate(R0)if v)for u in range(1024)]
ok=[]
for a,b in itertools.combinations_with_replacement(S,2):
 if any((W[u]+2-2*M.parity(u&a)-2*M.parity(u&b))%3==1 for u in range(1,1024)):continue
 ok.append((a,b))
assert not ok
print('PASS all 36 populations have internal65; all 2016 internal residual alternatives refuted')
