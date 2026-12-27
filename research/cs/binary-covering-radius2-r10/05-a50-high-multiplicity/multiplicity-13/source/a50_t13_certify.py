from a50_t13_group_screen import *
import json
certs=[]
for k,mult in sorted(groups.items()):
 z,gs=k
 if z>1:continue
 e,b,bl=group_setup(k)
 for bits in product(*[range(2) if s==2 else range(1) for s in gs]):
  if sum(bits)>2:continue
  g=(1 if z else 0)|sum(1<<ids[0] for bit,ids in zip(bits,bl) if bit)
  found=False
  for d in [4,5]:
   for bs in combinations(e,d):
    if rank(bs)!=d:continue
    sig=signatures(bs,g)
    if not histograms(sig):
     certs.append({'zero':z,'groups':gs,'bits':bits,'basis':bs})
     found=True;break
   if found:break
  assert found,(k,bits)
print('certificate count',len(certs),'dimension tally',Counter(len(x['basis']) for x in certs))
json.dump(certs,open('a50-t13-group-certs.json','w'),indent=2)
