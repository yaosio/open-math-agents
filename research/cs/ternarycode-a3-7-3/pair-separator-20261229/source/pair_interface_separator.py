"""Exact composition of disconnected components sharing at most two boundary words."""
from audit_occupancy_core_closure import *
def interaction(x,y):
 a,b=R[x],R[y];return sum(i!=j for i,j in zip(a[0],b[0]))+(a[1]^b[1]).bit_count()<3
def components(Q,G):
 Q=set(Q);C=[]
 while Q:
  st=[Q.pop()];cc=[]
  while st:
   x=st.pop();cc.append(x);n=G[x]&Q;Q-=n;st+=list(n)
  C.append(cc)
 return C
def interface(q):
 G={x:{y for y in q if y!=x and interaction(x,y)} for x in q}
 opts=[]
 for a,b in combinations(q,2):
  cc=components(set(q)-{a,b},G)
  if len(cc)<2:continue
  # Fixed coordinates of two boundary words up to columnwise sign inversion.
  A=pool(a)[0];Bpool=[w for w in pool(b) if all(not w[i+3] or R[a][1]>>i&1 or w[i+3]==1 for i in range(4))]
  Bpool=[w for w in Bpool if sum(x!=y for x,y in zip(A,w))>=3]
  opts.append((max(map(len,cc)),len(Bpool),a,b,cc,A,Bpool))
 if not opts:return None
 _,_,a,b,cc,A,Bpool=min(opts,key=lambda z:z[:2]);valid=list(Bpool);nodes=0;used=[]
 for c in sorted(cc,key=len):
  keep=[]
  for B in valid:
   v,n,s=solve([a,b]+c,False,100000,{a:A,b:B});nodes+=n
   if v is not False:keep.append(B)
  if len(keep)<len(valid):used+=c;valid=keep
  if not valid:return sorted([a,b]+used),nodes,len(Bpool),len(cc)
 return [],nodes,len(Bpool),len(cc)
if __name__=='__main__':
 data=[r['q'] for r in json.load(open('/tmp/a373-learned-local-reps.json'))]+[r['minimized'] for r in json.load(open('/tmp/a373-incremental-manifest.json'))]+[r['closure'] for r in json.load(open('/tmp/a373-phase-corrected-manifest.json'))]
 tested=det=0;t0=time.monotonic()
 for i,q in enumerate(data):
  t=time.monotonic();v=interface(q)
  if v is None:continue
  tested+=1;core,n,m,k=v
  if core:
   det+=1;assert possible(core,500000) is not True
  print(i,len(q),'core',len(core),'nodes',n,'signatures',m,'components',k,'time',round(time.monotonic()-t,5),flush=True)
 print('tested',tested,'detected',det,'total',time.monotonic()-t0,flush=True)
