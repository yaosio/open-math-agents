"""Independent exact verifier: only plain integer weights/coverage and
direct Hamming distances. Supports clique rows, odd cycle rows, and
single-level deficit branching (no SciPy, no LP solver)."""
import sys,json,itertools
N=2187
W=list(itertools.product(range(3),repeat=7))
def hd(a,b):return sum(x!=y for x,y in zip(W[a],W[b]))
def compat(S):return len(set(S))==len(S) and all(0<=v<N for v in S) and all(hd(a,b)>=3 for a,b in itertools.combinations(S,2))
def verify(r):
 S=r['words'];E=r.get('excluded',[]);assert compat(S) and len(set(E))==len(E) and all(0<=v<N for v in E) and not(set(S)&set(E));scale=r['scale'];assert type(scale)==int and scale>0
 c=[0]*N;cost=0
 for row in r['dual']:
  if len(row)==2:R,v=row;typ='clique';cap=1
  else:typ,R,cap,v=row
  assert len(set(R))==len(R) and all(0<=a<N for a in R) and type(v)==int and v>=0
  if typ=='clique':assert cap==1 and all(hd(a,b)<=2 for a,b in itertools.combinations(R,2))
  elif typ=='cycle':assert len(R)>=3 and len(R)%2==1 and cap==len(R)//2 and all(hd(a,b)<=2 for a,b in zip(R,R[1:]+R[:1]))
  else:raise ValueError(typ)
  cost+=cap*v
  for a in R:c[a]+=v
 assert cost==r['upper'] and cost<100*scale
 D=[v for v in range(N) if c[v]<scale];assert D==r['deficient']
 assert all(v in E or any(0<hd(v,s)<3 for s in S) for v in D)
 return S,D
for p in sys.argv[1:]:
 Q=json.load(open(p))
 for r in Q:
  if 'steps' in r:
   P,D=verify(r['previous']);S=r['words'];assert compat(S) and set(S)==set(P)-{r['deleted']}
   E=[]
   for x in r['steps']:
    v=x['vertex'];assert v not in E and v not in S and compat(S+[v])
    C,_=verify(x['certificate']);assert set(C)<=set(S)|{v} and x['certificate']['excluded']==E
    E.append(v)
   C,_=verify(r['conclusion']);assert set(C)<=set(S) and r['conclusion']['excluded']==E
   print('verified SEQUENTIAL core',len(S),'exclusions',len(E),'final bound',r['conclusion']['upper']/r['conclusion']['scale'])
  elif 'children' not in r:
   assert not r.get('excluded',[]);S,D=verify(r);print('verified',len(S),'bound',r['upper']/r['scale'],'deficient',len(D))
  else:
   assert not r['previous'].get('excluded',[]);P,D=verify(r['previous']);S=r['words'];assert compat(S) and set(S)==set(P)-{r['deleted']}
   need={v for v in D if all(not(0<hd(v,s)<3) for s in S)}
   assert {x['vertex'] for x in r['children']}==need
   for x in r['children']:
    assert not x['certificate'].get('excluded',[]);C,_=verify(x['certificate']);assert set(C)<=set(S)|{x['vertex']}
   print('verified BRANCH core',len(S),'children',len(need))
 print('ALL PASS',p,len(Q))
