"""Use a nonabelian exponent-three group as a factored trace invariant.
C++ group_verify checks identity-class candidate on all words and all
cyclic block transitions. Any successful DFA lifts by w -> w^3.
"""
import sys,json,time,subprocess,os
from dfa_cegis import Synth,accept
def group(w):
 a=[0]*6
 for c in map(int,w):
  if c==1:a[3]=(a[3]+a[0])%3
  if c==2:a[4]=(a[4]+a[0])%3;a[5]=(a[5]+a[1])%3
  a[c]=(a[c]+1)%3
 return tuple(a)
def validate(D):
 T,F=D;n=len(T)
 inp=' '.join([str(n)]+[str(j) for row in T for j in row]+[str(int(j)) for j in F])
 p=subprocess.run(['srs-aaa-babb/source/group_verify'],input=inp,text=True,capture_output=True,check=True)
 bad=[]
 for l in p.stdout.splitlines():
  t,u,*v=l.split()
  w=v[0] if v else None
  assert group(u)==(0,)*6 and (w is None or group(w)==(0,)*6)
  assert (not accept(D,u) if t=='+' else accept(D,u))
  if t=='>':assert not accept(D,w)
  bad.append((t,u,w))
 return bad
if __name__=='__main__':
 path=sys.argv[1];start=int(sys.argv[2]);end=int(sys.argv[3])
 if os.path.exists(path):r=json.load(open(path))
 else:
  r=[]
  for t,u,v in json.load(open('srs-aaa-babb/source/cegis-records.json')):
   r.append([t,u*3,v*3 if v is not None else None])
  r.extend([x for x in json.load(open('srs-aaa-babb/source/neutral-records.json')) if group(x[1])==(0,)*6 and (x[2] is None or group(x[2])==(0,)*6)])
 for n in range(start,end+1):
  S=Synth(n,r);t=time.monotonic();k=0
  while True:
   S.sol.conf_budget(100000);sat=S.sol.solve_limited(expect_interrupt=True)
   if sat is None:print('UNKNOWN budget',n,k,'time',time.monotonic()-t,flush=True);break
   if not sat:print('UNSAT',n,k,'time',time.monotonic()-t,flush=True);break
   M=set(x for x in S.sol.get_model() if x>0)
   D=([[next(j for j in range(n) if S.T[i][c][j] in M) for c in range(3)] for i in range(n)], [f in M for f in S.F])
   bad=validate(D)
   if not bad:
    print('CERTIFICATE',n,D,flush=True);json.dump(D,open(path+'.certificate','w'));sys.exit(0)
   new=0
   for typ,u,w in bad:
    if S.add(typ,u,w):r.append([typ,u,w]);new+=1
   assert new;S.propagate();k+=1
   if k%10==0:print(n,k,'samples',len(r),'time',time.monotonic()-t,flush=True);json.dump(r,open(path,'w'))
   if time.monotonic()-t>60:print('UNKNOWN time',n,k,flush=True);break
  json.dump(r,open(path,'w'));S.sol.delete()
