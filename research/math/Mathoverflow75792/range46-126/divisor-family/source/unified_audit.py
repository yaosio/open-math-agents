"""Independent ordinary replay of dense/sparse bounds and every nonpacked split."""
import json,sys,time
sys.set_int_max_str_digits(0)
from frontier import upper
from range_shared import cheap as cg
p='intcomplexity/';rows=json.load(open(p+'rows-light-m243b30-60-65.json'));S=json.load(open(p+'hash-slots-m243b30.json'));F=json.load(open(p+'family-min-m243b30-60-65.json'));v=[1];E=upper(129);D=json.load(open(p+'periodic-243-30.json'));T=D['small'];C=D['C'];start=time.perf_counter()
for pr,e in F['factors']:v=[m*pr**a for a in range(e+1) for m in v]
loc={v[i]:i for i,k in F['exact_indices']}
def cheap(m,k):
 if cg(E,m,k):return True
 return (T[k][m%243] if k<30 else 3**((k-30)//3)*C[(k-30)%3][m%243])<m
def blocked(m,k):
 if cheap(m,k):return True
 for c in (1,43,87):
  r=S[((m%2411)+c*((m//2411)%2411)+c*c*((m//2411**2)%2411))%2411]
  if r and r['m']==m and k<=r['k']:return True
 return False
count=0
for m,k in zip(v,F['bounds']):assert k<=129 and blocked(m,k),(m,k)
for r in rows:
 m,k,c=r['m'],r['k'],r['c']; assert 2<=m and k<=129 and 2<=c and 2*c<=k and E[c]+E[k-c]<m
 z=r['addCode']
 for x in range(E[c-1]+1):
  if 0<x<m:
   a=z%1000;z//=1000
   assert a<k and blocked(x,a) and blocked(m-x,k-a-1),(m,x,a,k)
   count+=1
 if m in loc:continue
 ds=[1]
 for pr,e in reversed(r['fs']):ds=[pr**a*x for a in range(e+1) for x in ds]
 z=r['code']
 for x in ds:
  y=m//x
  if 1<x<=y:
   a=z%1000;z//=1000
   assert a<k and blocked(x,a) and blocked(y,k-a-1),(m,x,y,a,k)
   count+=1
print('all family slots',len(v),'sparse slots',len(S),'passed; remaining splits',count,'seconds',time.perf_counter()-start)
