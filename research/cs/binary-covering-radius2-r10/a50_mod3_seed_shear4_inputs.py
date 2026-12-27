import json,sys
stage=sys.argv[1]
if stage=='orbits':
 A=json.load(open('a50-near-affine-autos.json'));print(len(A))
 for cols,_ in A:print(*cols)
 D=json.load(open('a50-mod3-seed-shear4-modes.json'));print(len(D))
 for Q,xs in D:print(*Q)
else:
 A=json.load(open('a50-order3-seven-holes.json'));R=[0]+[(sum(x^d in A for x in A)//2-1)%3 for d in range(1,1024)];g=[1 if sum(1-2*((a&x).bit_count()%2)for a in A)%3==0 else -1 for x in range(1024)];g[0]=1
 print(*R);print(*g)
 P=[(l[1],l[2])for l in json.load(open('a50-mod3-seed-marginal-certs.json'))['certs']]
 print(len(P));print(*[x for ab in P for x in ab])
 if stage=='filter':print(open('a50-mod3-seed-shear4-orbits.txt').read(),end='')
 elif stage=='lift':
  cs=set(P)
  for _,_,pairs in json.load(open('a50-mod3-seed-fourier4-certs.json'))['proofs']:
   for a,b in pairs:cs.add((a,b))
  print(len(cs));print(*[x for ab in sorted(cs)for x in ab])
  for line in open('a50-mod3-seed-shear4-filter.out'):
   z=list(map(int,line.split()));i,n=z[:2]
   if n==28:continue
   print(i,n,*z[4:4+64+n])
 else:raise ValueError(stage)
