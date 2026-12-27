import json,numpy as np
A=json.load(open('a50-order3-seven-holes.json'));r=[0]*1024
for i,x in enumerate(A):
 for y in A[:i]:r[x^y]+=1
for i in range(1,1024):r[i]-=1
R=[x%3 for x in r];W=[sum((1-2*((u&x).bit_count()%2))*R[x] for x in range(1024))for u in range(1024)]
F={u:(-6-W[u])//3 for u in range(1,1024) if W[u]%3==0};F[0]=28
fixed=set(F)
def bad(L):
 vals=[sum((1-2*((i&j).bit_count()%2))*F[u]for j,u in enumerate(L))for i in range(len(L))]
 return any(x<0 or x%len(L) for x in vals)
def go():
 seen=set();covered=set();cert=[]
 for a in sorted(fixed-{0}):
  L=(0,a)
  if bad(L):cert.append(L);covered.update(c for c in range(1024)if ((a&c).bit_count()%2)==0)
 print('d1',len(cert),len(covered),flush=True)
 for a in sorted(fixed-{0}):
  for b in sorted(fixed-{0}):
   if a>=b or a^b not in fixed or b>a^b:continue
   L=(0,a,b,a^b)
   if bad(L):
    cert.append(L);covered.update(c for c in range(1024)if not ((a&c).bit_count()%2 or (b&c).bit_count()%2))
   seen.add(tuple(sorted(L)))
 print('d2',len(cert),len(covered),'planes',len(seen),flush=True)
 if len(covered)==1024:
  json.dump({'certs':cert,'uncovered':[]},open('a50-mod3-seed-marginal-certs.json','w'));return cert
 known=set()
 for L in sorted(seen):
  for c in sorted(fixed-{0}):
   if c<=L[-1] or any(c^u not in fixed for u in L):continue
   LL=tuple(sorted(L+tuple(c^u for u in L)))
   if LL in known:continue
   known.add(LL)
   if bad(LL):
    hits={x for x in range(1024)if all((x&u).bit_count()%2==0 for u in LL)}
    if hits-covered:
     cert.append(LL);covered|=hits
 print('d3',len(cert),len(covered),'tested',len(known),flush=True)
 json.dump({'certs':cert,'uncovered':sorted(set(range(1024))-covered)},open('a50-mod3-seed-marginal-certs.json','w'))
if __name__=='__main__':go()
