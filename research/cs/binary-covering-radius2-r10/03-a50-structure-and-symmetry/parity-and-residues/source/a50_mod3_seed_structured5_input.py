import json
A=json.load(open('a50-order3-seven-holes.json'));R=[0]+[(sum(x^d in A for x in A)//2-1)%3 for d in range(1,1024)];g=[1 if sum(1-2*((a&x).bit_count()%2)for a in A)%3==0 else -1 for x in range(1024)]
print(*R);print(*g)
cs=set()
for L in json.load(open('a50-mod3-seed-marginal-min.json')):cs.add((L[1],L[2]))
for _,_,pairs in json.load(open('a50-mod3-seed-fourier4-certs.json'))['proofs']:
 for a,b in pairs:cs.add((a,b))
print(len(cs));print(*[x for c in sorted(cs)for x in c])
for Q,xs in json.load(open('a50-mod3-seed-structured5-modes.json')):print(len(xs),*Q,*xs)
