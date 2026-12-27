import json
import a50_mod3_seed_structured_flats as M
A=json.load(open('a50-order3-seven-holes.json'));R=[0]+[(sum(x^d in A for x in A)//2-1)%3 for d in range(1,1024)];g=[1 if sum(1-2*((a&x).bit_count()%2)for a in A)%3==0 else -1 for x in range(1024)];g[0]=1
print(*R);print(*g)
B=M.span(M.bb);inv={x:i for i,x in enumerate(B)};print(*[inv[x]>>6 for x in range(1024)])
sets={(a,b):p for a,b,p in json.load(open('a50-mod3-seed-U-line-capacity.json'))}
cs=set()
for L in json.load(open('a50-mod3-seed-marginal-min.json')):cs.add((L[1],L[2]))
for _,_,pairs in json.load(open('a50-mod3-seed-fourier4-certs.json'))['proofs']:
 for a,b in pairs:cs.add((a,b))
print(len(cs));print(*[x for ab in sorted(cs)for x in ab])
for a,b,Q,xs in json.load(open('a50-mod3-seed-U-line-modes.json')):
 if len(xs)!=14:continue
 p=sorted(sets[a,b]);print(a,b,len(xs),len(p),*[x for ab in p for x in ab],*Q,*xs)
