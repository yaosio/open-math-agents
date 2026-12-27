import a50_mod3_seed_structured_flats as M,json,itertools,collections
A=json.load(open('a50-order3-seven-holes.json'));B=M.span(M.bb);R=[0]+[(sum(x^d in A for x in A)//2-1)%3 for d in range(1,1024)]
certs=[(l[1],l[2])for l in json.load(open('a50-mod3-seed-marginal-certs.json'))['certs']]
full=(1<<1024)-1;cache={}
def walsh(v):
 a=v.copy()
 for k in (1,2,4,8,16,32,64,128,256,512):
  for i in range(0,1024,2*k):
   for j in range(i,i+k):
    x,y=a[j],a[j+k];a[j]=x+y;a[j+k]=x-y
 return a
def mask(a,b):
 key=a,b
 if key not in cache:cache[key]=sum(1<<c for c in range(1024)if not(M.parity(a&c)or M.parity(b&c)))
 return cache[key]
def run(R):
 W=walsh(R);m=(202-sum(R))//3;assert (202-sum(R))%3==0 and m>=0
 cov=0
 def test(a,b):
  nonlocal cov
  if W[a]%3 or W[b]%3 or W[a^b]%3:return False
  x,y,z=[(-6-W[u])//3 for u in (a,b,a^b)]
  vals=[m+x+y+z,m-x+y-z,m+x-y-z,m-x-y+z]
  if min(vals)<0 or any(v%4 for v in vals):cov|=mask(a,b)
  return cov==full
 for a,b in certs:
  if test(a,b):return True
 F=[u for u in range(1,1024)if W[u]%3==0]
 for a in F:
  for b in F:
   if a<b<(a^b) and test(a,b):certs.append((a,b));return True
 return False
for a,b in itertools.combinations((2,3,5,9,13),2):
 D=json.load(open(f'a50-mod3-seed-U-line-special-{a}-{b}.json'));live=[]
 for i,j in D['live']:
  RR=R.copy()
  for x,k in enumerate(D['idx']):RR[B[x+64*a]]=D['mat'][i][k];RR[B[x+64*b]]=D['mat'][j][k]
  if not run(RR):live.append((i,j))
 print(a,b,'tested',len(D['live']),'live',len(live),flush=True)
 if live:json.dump(live,open(f'a50-mod3-seed-U-line-special-{a}-{b}-remaining.json','w'))
