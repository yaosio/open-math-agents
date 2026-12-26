"""Closed-form O(n)-orbit core for five-letter reservoir construction.
Covers isolated forced weights and special singleton conflicts without
enumerating the full 5^n words. Pair and half triple gadgets plus pumped
fixed base core. Verification is core-only; full attachment separate."""
import json,sys,time
from db_A_pair_gadget import encode,decode,orbit,gadget

K=5
def from_source(f):
 d=json.load(open(f));d=d.get('core',d)
 p={int(s):int(t)for s,t in d['next'].items()}
 z={int(s):tuple(b)for s,b in d['buffers'].items()}
 return {'next':p,'buffers':z}

def finish(n,pp,buf):
 L=5**n;m=5**(n-1);assert set(pp)==set(buf)==set(pp.values())
 for s,z in buf.items():
  w=decode(s,n);assert sum(z)==5 and min(z)>=0
  H=[w.count(a)+z[a]for a in range(5)];assert max(H)<=n,(s,z,H)
  assert all(2<=H[a]+H[(a+1)%5]<=n+2 for a in range(5)),(s,z,H)
  t=pp[s];assert s%m==t//5
  q=list(z);q[(w[0]+1)%5]+=1;q[t%5]-=1
  assert tuple(q)==buf[t],(s,t,z,q,buf[t])
 rem=set(pp);cyc=[]
 while rem:
  s=min(rem);q=[s];rem.remove(s);a=pp[s]
  while a!=s:q.append(a);rem.remove(a);a=pp[a]
  cyc.append(q)
 # default orbit list; each complete included
 F=lambda s:s%m*5+(s//m+1)%5
 rem=set(pp);reps=[]
 while rem:
  s=min(rem);reps.append(s);rem.remove(s);a=F(s)
  while a!=s:rem.remove(a);a=F(a)
 return {'next':pp,'buffers':buf,'cycles':cyc,'orbit_reps':reps}

def pump(n,N,base,gaps):
 m=5**(n-1);M=5**(N-1);F=lambda s:s%m*5+(s//m+1)%5;FI=lambda s:(s%5-1)%5*m+s//5;G=lambda s:s%M*5+(s//M+1)%5
 p=base['next'];z=base['buffers'];rem=set(p);sm={};Q=set()
 while rem:
  s=min(rem);o=[s];rem.remove(s);a=F(s)
  while a!=s:o.append(a);rem.remove(a);a=F(a)
  ins=gaps(s);assert len(ins)==n and sum(ins)==N-n
  w=decode(s,n);a=encode([w[i]for i in range(n)for j in range(1+ins[i])]);q=[a];b=G(a)
  while b!=a:q.append(b);b=G(b)
  assert len(q)*n==len(o)*N
  assert not Q.intersection(q);Q.update(q)
  for i,t in enumerate(o):sm[t]=q[((i//n)*N+i%n+sum(ins[:i%n]))%len(q)]
  for i,t in enumerate(o):
   u=sm[t]
   for _ in range(1+ins[i%n]):u=G(u)
   assert u==sm[F(t)]
 assert len(set(sm.values()))==len(p)
 pp={s:G(s)for s in Q};dd={sm[s]:a for s,a in z.items()}
 for s,t in p.items():
  u=FI(t);assert sm[s]%M==sm[u]%M,(n,N,s,u)
  pp[sm[s]]=G(sm[u]);q=G(sm[u]);steps=0
  while q!=sm[t]:
   assert q not in dd;dd[q]=z[t];q=G(q);steps+=1;assert steps<=N-n
 return finish(N,pp,dd)

def half_triple(N):
 assert N>=6 and N%2==0
 n=6;h=N//2;src=from_source('dbreservoir-color-fast-6-5.json')
 A=orbit(6,2);B=orbit(6,3);m=5**5
 # helper representative 003033
 c=encode([0,0,3,0,3,3]);C=[c];F=lambda s:s%m*5+(s//m+1)%5;a=F(c)
 while a!=c:C.append(a);a=F(a)
 Q=set(A+B+C);base={'next':{s:src['next'][s]for s in Q},'buffers':{s:src['buffers'][s]for s in Q}}
 assert set(base['next'].values())==Q
 opts={min(A):(1,4),min(B):(0,3),min(C):(0,4)}
 def gaps(s):
  a,b=opts[s];ins=[0]*6;ins[a]+=h-3;ins[b]+=h-3;return ins
 return pump(6,N,base,gaps)

def build(n):
 assert n>=8
 h=n//2
 # For even n, reserve top two weights for the half triple.
 end=h-2 if n%2==0 else h
 baseN=5 if end%2==0 else 7
 f='dbreservoir-unsatcore-exact-5-5.json'if baseN==5 else 'dbreservoir-color-compact-7-5.json'
 base=pump(baseN,n,from_source(f),lambda s:[n-baseN]+[0]*(baseN-1))
 pp=dict(base['next']);dd=dict(base['buffers']);pieces=[('base',baseN,len(base['orbit_reps']))]
 for w in range(baseN//2+1,end+1,2):
  d,status=gadget(n,w);assert d,(n,w,status)
  assert not set(pp)&set(d['next']),(n,w,'overlap')
  pp.update(d['next']);dd.update(d['buffers']);pieces.append(('pair',w,2))
 if n%2==0:
  d=half_triple(n);assert not set(pp)&set(d['next']),(n,'half overlap')
  pp.update(d['next']);dd.update(d['buffers']);pieces.append(('half triple',h,3))
 full=finish(n,pp,dd)
 # every isolated weight, marker P and leaf conflict pair represented.
 for w in range(1,h+1):assert encode([0]*(n-w)+[3]*w)in pp,(n,w)
 for tail in [[1,0],[1,0,0],[1,1,0]]:assert encode([0]*(n-len(tail))+tail)in pp,(n,tail)
 full['pieces']=pieces
 return full
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
  st=time.perf_counter();d=build(n);print(n,'core orbits',len(d['orbit_reps']),'states',len(d['next']),'cycles',len(d['cycles']),'pieces',d['pieces'],'sec',round(time.perf_counter()-st,4),flush=True)
  if n<=50:json.dump(d,open(f'dbsymbolic-core-{n}-5.json','w'))

