import json,sys
stage=sys.argv[1]
if stage=='orbits':
 A=json.load(open('a50-near-affine-autos.json'));print(len(A))
 for cols,_ in A:print(*cols)
 print(open('a50-mod3-seed-compact3-keys.txt').read(),end='')
elif stage=='all-marginals':
 A=json.load(open('a50-order3-seven-holes.json'));R=[0]+[(sum(x^d in A for x in A)//2-1)%3 for d in range(1,1024)]
 for l in json.load(open('a50-mod3-seed-marginal-certs.json'))['certs']:
  a,b=l[1:3];m=[0]*4
  for x,v in enumerate(R):m[( (a&x).bit_count()%2 )+2*((b&x).bit_count()%2)]+=v
  for i,v in enumerate(m):
   tar=46 if i==0 else 52
   if v>tar:print(2,i,v-tar,a,b)
 print(open('a50-mod3-seed-deep-marginals.txt').read(),end='')
else:
 A=json.load(open('a50-order3-seven-holes.json'));R=[0]+[(sum(x^d in A for x in A)//2-1)%3 for d in range(1,1024)];g=[1 if sum(1-2*((a&x).bit_count()%2)for a in A)%3==0 else -1 for x in range(1024)];g[0]=1
 print(*R)
 if stage=='residue':sys.exit()
 print(*g)
 if stage=='filter':
  P=[(l[1],l[2])for l in json.load(open('a50-mod3-seed-marginal-certs.json'))['certs']];print(len(P));print(*[x for ab in P for x in ab])
  print(open('a50-mod3-seed-compact3-orbits.txt').read(),end='')
 elif stage=='pop':print(open('a50-mod3-seed-compact3-filter.out').read(),end='')
 elif stage=='block':print(open('a50-mod3-seed-rank7-pop-filter.out').read(),end='')
 elif stage=='deep':print(open('a50-mod3-seed-rank7-block-filter.out').read(),end='')
 elif stage=='lift':print(open('a50-mod3-seed-rank7-deep-filter.out').read(),end='')
 elif stage=='auditfilter':print(open('a50-mod3-seed-compact3-orbits.txt').read(),end='')
 else:raise ValueError(stage)
