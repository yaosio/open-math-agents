"""Uniform contacts from pumped fixed base cycles, verified
symbolically in N. Remaining two cycles per base need a star
or nonstar bridge."""
from symbolic_core_catalogue import *
from symbolic_buffer_safe import audit
from attach_exceptions import free,key
from core.db_symbolic_five_core import from_source,finish

def base_data(n):
 file='dbreservoir-unsatcore-exact-5-5.json'if n==5 else 'dbreservoir-color-compact-7-5.json'
 c=from_source(str(Path(__file__).parent/'core'/file))
 return finish(n,c['next'],c['buffers'])
def phases_map(n,c):
 m=5**(n-1);F=lambda s:s%m*5+(s//m+1)%5;R=set(c['next']);D={}
 while R:
  s=min(R);a=s;i=0
  while True:
   R.remove(a);D[a]=i%n;i+=1;a=F(a)
   if a==s:break
 return D
def edit_template(n,s,r,y,n0=12,slope=1):
 w=decode(s,n);extra=n0-n
 j=0 if r==0 else n-r
 S=[(x,1,(0,))for x in w];S[j]=(w[j],1+extra,(slope,))
 if j==0:
  T=[(y,1,(0,)),(w[0],extra,(slope,))]+S[1:]
 else:T=[(y,1,(0,))]+S[1:]
 return tuple(S),tuple(T)
def free_template(T):return free(tuple(x for x,l,P in T if l))
def solve(n):
 c=base_data(n);D=phases_map(n,c);out=[];missing=[]
 for ci,L in enumerate(c['cycles']):
  opts=[]
  for s in L:
   x=decode(s,n)[0];z=c['buffers'][s]
   for y in range(5):
    if y==x:continue
    zz=list(z);zz[(x+1)%5]+=1;zz[(y+1)%5]-=1
    if tuple(zz)!=(1,)*5:continue
    S,T=edit_template(n,s,D[s],y)
    if free_template(T)or might_core(T)or not audit(T,zz):continue
    opts.append((s,y,S,T,z))
  if opts:
   e=opts[0];out.append((ci,e))
   print(n,'cycle',ci,'uniform forced contacts',len(opts),'chosen',e,flush=True)
  else:missing.append(ci);print(n,'cycle',ci,'no uniform',flush=True)
 return out,missing
if __name__=='__main__':
 A={}
 for n in(5,7):
  A[n]=solve(n)
 json.dump(A,open('base-core-uniform.json','w'),separators=(',',':'))
