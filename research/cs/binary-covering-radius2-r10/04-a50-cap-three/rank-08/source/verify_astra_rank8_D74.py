from verify_astra_rank8_radical import *
d=json.load(open('astra-rank8-D74-onecoset.json'))
exp={}
for t in data['live']:
 if t[0]!=74:continue
 n=prep(t)[-1]; ms=[m for m in range(16)if m.bit_count()%2 and all((x>=10 if (m>>j)&1 else x==0 or x>=14)for j,x in enumerate(n))]
 if ms:exp[key(t)]=ms
seen=set();fin=[]
for t,y in d['excluded']:
 check(t,y,(0,));kk=key(t);assert kk in exp and kk not in seen;seen.add(kk)
for t in d['live']:
 kk=key(t);assert kk in exp and kk not in seen;seen.add(kk)
 fin.append([t[:5],prep(t)[-1],exp[kk]])
assert seen==set(exp)
print('PASS D74 onecoset',len(seen),'excluded',len(d['excluded']))
expected={(tuple(t[0][:4])+tuple(t[0][4]),tuple(t[1]),mask)for t in fin for mask in t[2]}
d3=json.load(open('astra-rank8-D74-block-spectra.json'));assert not d3['live']
seen=set()
for t,n,mask,y in d3['excluded']:
 D,R,m,k,ys=t;a,b,c=spec[D,R,m,k];vals=(1,-3,5,-7)
 target=[255]+[v-ys.count(q)for v,q in zip([a,b,c,k],vals)]+[256*j-j*j for j in n]+[45 for j in n if j==10]
 assert sum(target[1:5])==1020
 assert len(y)==len(target) and sum(a*b for a,b in zip(y,target))<0
 count=0
 for yy in itertools.product(vals,repeat=4):
  xx=[inv(yy,j)//2 for j in range(4)]
  assert all(inv(yy,j)%2==0 for j in range(4))
  if any(abs(x)>j or (x-j)%4 or ((mask>>i)&1 and abs(x)==j) or (j==10 and abs(x) not in (2,6)) for i,(j,x) in enumerate(zip(n,xx))):continue
  col=[1]+[yy.count(v)for v in vals]+[x*x for x in xx]+[int(abs(x)==6)for x,j in zip(xx,n)if j==10]
  assert sum(a*b for a,b in zip(y,col))>=0;count+=1
 assert count
 kk=(tuple(t[:4])+tuple(ys),tuple(n),mask);assert kk in expected and kk not in seen;seen.add(kk)
assert seen==expected
print('PASS all D74 final block spectra',len(seen),'exact duals; D74 eliminated')
