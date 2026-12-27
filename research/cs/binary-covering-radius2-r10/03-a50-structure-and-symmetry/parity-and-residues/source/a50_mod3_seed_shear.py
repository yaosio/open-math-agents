import a50_mod3_seed_structured_flats as M
import json
T=json.load(open('a50-near-affine-autos.json'));inv=[0]*1024
for j,u in enumerate(M.umap):inv[u]=j
S=set()
for cols,_ in T:
 def dual(u):return sum(M.parity(u&v)<<i for i,v in enumerate(cols))
 tran=[inv[dual(M.umap[1<<j])]for j in range(10)]
 if any((tran[j]&63)!=1<<j for j in range(6))or any(tran[j]!=1<<j for j in range(6,10)):continue
 s=sum((tran[j]>>6)<<(4*j)for j in range(6));S.add(s)
B=M.basis(S);assert set(M.span(B))==S
print('shears',len(S),'basis',len(B),[hex(x)for x in B])
Ss=[M.span([(a>>(4*j))&15 for j in range(6)])for a in B]
json.dump(Ss,open('a50-mod3-seed-shear-generators.json','w'))
