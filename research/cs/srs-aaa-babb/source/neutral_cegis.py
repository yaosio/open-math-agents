"""Condition all invariant obligations on zero Parikh vector mod 3.
Actual periodic firing traces have every position hit a multiple of 3 times.
The rational block transducer preserves the neutral class; validate its
product reachability including three modular coordinates, not word length.
"""
import sys,os,json,itertools,collections,time
from dfa_cegis import Synth,run,accept
from nfa_cegis import NSynth
M=3
states=list(itertools.product(range(3),repeat=3)); zero=(0,0,0)
def inc(v,c):return tuple((x+(i==c))%3 for i,x in enumerate(v))
def neg(v):return tuple(-x%3 for x in v)
def neutral(w):return all(w.count(c)%3==0 for c in '012')
def seed_bad(D):
 T,F=D;seen={(0,False,0):''};q=collections.deque(seen)
 while q:
  i,last,k=q.popleft();w=seen[i,last,k]
  if last and k==0 and not F[i]:return w
  for j,v,l,h in [(run(D,'000',i),'000',False,k),(T[i][1],'1',True,(k+1)%3)]:
   z=(j,l,h)
   if z not in seen:seen[z]=w+v;q.append(z)
def target_bad(D):
 T,F=D;seen=set();p=run(D,'222');w='222'
 while p not in seen:
  if F[p]:return w
  seen.add(p);p=run(D,'222',p);w+='222'
def pair_reach(D,a,b):
 T,F=D;q=collections.deque([(a,b,zero)]);seen={(a,b,zero):''}
 while q:
  i,j,v=q.popleft();w=seen[i,j,v]
  for c in range(3):
   z=T[i][c],T[j][c],inc(v,c)
   if z not in seen:seen[z]=w+str(c);q.append(z)
 return seen
def rotation_bad(D,limit=8):
 T,F=D;N=len(T);ret=[]
 pairs={(a,b):pair_reach(D,a,b) for a in range(N) for b in range(N)}
 for p,r in itertools.product(range(N),repeat=2):
  X={};Y={}
  for (u,v,h),w in pairs[0,r].items():
   if u==p and not F[v] and h not in X:X[h]=w
  for (u,v,h),w in pairs[p,0].items():
   if F[u] and v==r and neg(h) not in Y:Y[neg(h)]=w
  for h in X.keys()&Y.keys():
   x=X[h];y=Y[h];assert neutral(x+y) and accept(D,x+y) and not accept(D,y+x)
   ret.append((x+y,y+x))
 return sorted(set(ret),key=lambda z:len(z[0]))[:limit]
def image_bad(D,limit=12):
 T,F=D;ret=[];q=collections.deque([(0,0,0,True,zero)]);seen={(0,0,0,True,zero):('','')}
 while q:
  p,r,m,bd,h=q.popleft();x,y=seen[p,r,m,bd,h]
  if bd and h==zero and F[p] and not F[r]:
   assert neutral(x) and neutral(y);ret.append((x,y))
   if len(ret)>=limit:return ret
  z=T[p][2],r,(m+1)%3,False,inc(h,2)
  if z not in seen:seen[z]=(x+'2',y);q.append(z)
  for b in (0,1):
   a=(b-m)%3;s=run(D,'0'*a,r);zseen=set()
   while s not in zseen:
    zseen.add(s);z=T[p][b],T[s][b+1],0,True,inc(h,b)
    if z not in seen:seen[z]=(x+str(b),y+'0'*a+str(b+1));q.append(z)
    a+=3;s=run(D,'000',s)
 return ret
def validate_neutral(D):
 a=seed_bad(D);b=target_bad(D);r=rotation_bad(D);t=image_bad(D)
 return ([('+',a,None)] if a is not None else [])+([('-',b,None)] if b is not None else [])+[('>',x,y) for x,y in r+t]
if __name__=='__main__':
 path=sys.argv[1];start=int(sys.argv[2]);end=int(sys.argv[3]);mode=sys.argv[4] if len(sys.argv)>4 else 'dfa'
 r=json.load(open(path)) if os.path.exists(path) else [[t,u,v] for t,u,v in json.load(open('srs-aaa-babb/source/cegis-records.json')) if neutral(u) and (v is None or neutral(v))]
 for n in range(start,end+1):
  S=(Synth if mode=='dfa' else NSynth)(n,r);t=time.monotonic();k=0
  while True:
   try:
    if mode=='dfa':
     S.sol.conf_budget(200000);sat=S.sol.solve_limited(expect_interrupt=True)
     if sat is None:raise TimeoutError
     if not sat:D=None
     else:
      M=set(x for x in S.sol.get_model() if x>0)
      D=([[next(j for j in range(n) if S.T[i][c][j] in M) for c in range(3)] for i in range(n)], [f in M for f in S.F])
    else:D,N=S.dfa()
   except TimeoutError:print('UNKNOWN budget',n,k,'time',time.monotonic()-t,flush=True);break
   if D is None:print('UNSAT',n,k,'time',time.monotonic()-t,flush=True);break
   bad=validate_neutral(D)
   if not bad:
    print('CERTIFICATE',n,D,flush=True);json.dump(D,open(path+'.certificate','w'));sys.exit(0)
   new=0
   for typ,u,w in bad:
    if S.add(typ,u,w):r.append([typ,u,w]);new+=1
   assert new;k+=1
   if mode=='dfa':S.propagate()
   if k%20==0:print(n,k,'DFA',len(D[0]),'samples',len(r),'time',time.monotonic()-t,flush=True);json.dump(r,open(path,'w'))
   if time.monotonic()-t>90:print('UNKNOWN time',n,k,flush=True);break
  json.dump(r,open(path,'w'));S.sol.delete()
