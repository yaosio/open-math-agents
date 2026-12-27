from itertools import product
roots=[]
for G0 in range(6,15,2):
 Q=(G0*G0-48)//2
 M=(56+Q//2,47-Q//2,(30+G0)//2,(30-G0)//2)
 if min(M)<0:continue
 roots.append((G0,M))
print('two-sided roots',roots)
with open('a50-t10-rank9-twosided-max-options.in','w') as out:
 print(len(roots),file=out)
 for G0,M in roots:
  gg=int(G0%4==0);print(gg,*M,file=out)
  for k in range(11):
   X=10-2*k
   for ga in [0,1]:
    L=set()
    for W,G in product(range(-16,17,2),range(-G0,G0+1,2)):
     if W%4!=(0 if ga else 2)or G%4!=(0 if ga^gg else 2):continue
     U=(W*W+G*G-2*X*X-76)//4;V=(W*W-G*G-2*X*X-16)//4
     if (W*W+G*G-2*X*X-76)%4 or (W*W-G*G-2*X*X-16)%4:continue
     p=(W-2*X+G)//2;q=(W-2*X-G)//2
     z=(U,V,p,q)
     if any(abs(x)>m or (x-m)%2 for x,m in zip(z,M)):continue
     L.add(z)
    print(len(L),*(x for v in sorted(L)for x in v),file=out)
