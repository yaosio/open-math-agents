import itertools,collections,time,json
# T0 shapes from complete relation code catalogue.
def shapes(zero):
 s=open('a50-rank9-relcodes-16.bin','rb').read();m=16-zero
 for j in range(0,len(s),64):
  w=s[j:j+64];z=[16-2*x for x in w]
  for a in [1,2,4,8,16,32]:
   for i in range(0,64,2*a):
    for k in range(a):x,y=z[i+k],z[i+k+a];z[i+k],z[i+k+a]=x+y,x-y
  if z[0]!=64*zero:continue
  C=[x for x in range(64)for k in range(z[x]//64)][zero:];rr=[sum(((x>>i)&1)<<jj for jj,x in enumerate(C))for i in range(6)]
  bas=[(1<<m)-1];span={0,bas[0]}
  for x in range(1<<m):
   if x not in span and all((x&r).bit_count()%2==0 for r in rr):bas.append(x);span|={y^x for y in span}
  T=sorted(sum(((x>>jj)&1)<<i for i,x in enumerate(bas[1:]))for jj in range(m))
  yield j//64,T
def match(C):
 if not C:yield ();return
 a=C[0]
 for b in C[1:]:
  for M in match([x for x in C if x not in (a,b)]):yield (a^b,)+M
def rows(T):
 S=set(T);R=set()
 for d in range(1,32):
  if S&{x^d for x in S}:continue
  C=sorted(set(range(32))-S-{x^d for x in S})
  for m in set(tuple(sorted(M))for M in match(C)):
   for p in set(itertools.permutations(m)):R.add((d,*p))
 return sorted(R)
def solve(R,dist,cap=100000):
 if not R:return False,0
 extra=(0,(1<<dist)-1);bad={x^y for x in extra for y in [0,1,2,4,8]};good=set(range(16))-bad
 C=[(y,y^1,y^2,y^4,y^8)for y in sorted(good)];active=set(x for c in C for x in c)
 idx=[[0]*32 for _ in range(5)]
 for i,r in enumerate(R):
  for p,d in enumerate(r):idx[p][d]|=1<<i
 P=[sorted((x,x^d)for x in active if x^d in active and x<x^d)for d in range(1,16)]
 # 2 loss per equal pair; extra/base pairs <=4, extra/extra<=1, T provides 12/1/0 directions.
 caps=[(4+(extra[0]!=extra[1] and extra[0]^extra[1]==d)+(12 if d.bit_count()==1 else (1 if d.bit_count()==2 else 0)))//2 for d in range(1,16)]
 allrows=(1<<len(R))-1;ALL=(1<<32)-2;domains=[ALL]*16
 for p in set(x for c in C for x in c):
  D=ALL
  for c in C:
   if p in c:D&=sum(1<<d for d in range(1,32)if idx[c.index(p)][d])
  domains[p]=D
 def options(p,D):
  m=0
  while D:
   v=D&-D;D^=v;m|=idx[p][v.bit_length()-1]
  return m
 nodes=0
 def dfs(D,RR):
  nonlocal nodes
  nodes+=1
  if nodes>cap:return None
  change=True
  while change:
   change=False
   for c,cr in enumerate(C):
    r=RR[c]
    for p,x in enumerate(cr):r&=options(p,D[x])
    if not r:return False
    RR[c]=r
    for p,x in enumerate(cr):
     new=sum(1<<d for d in range(1,32)if D[x]>>d&1 and r&idx[p][d])
     if not new:return False
     if new!=D[x]:D[x]=new;change=True
   for pairs,lim in zip(P,caps):
    n=sum(D[x]==D[y]and D[x].bit_count()==1 for x,y in pairs)
    if n>lim:return False
    if n==lim:
     for x,y in pairs:
      if D[x]==D[y]and D[x].bit_count()==1:continue
      if D[x].bit_count()==1 and D[y]&D[x]:D[y]^=D[x];change=True
      if D[y].bit_count()==1 and D[x]&D[y]:D[x]^=D[y];change=True
      if not D[x] or not D[y]:return False
  v=min((x for x in active if D[x].bit_count()>1),default=-1,key=lambda x:D[x].bit_count())
  if v<0:return True
  z=D[v];unk=False
  while z:
   q=z&-z;z^=q;N=D.copy();N[v]=q;r=dfs(N,RR.copy())
   if r is True:return True
   if r is None:return None
  return False
 r=dfs(domains,[allrows]*len(C));return r,nodes
if __name__=='__main__':
 start=time.time();H=collections.Counter();out=[]
 for i,T in shapes(4):
  R=rows(T);rs=[]
  for d in range(5):
   s,n=solve(R,d);H[str(s)]+=1;rs.append((s,n))
  out.append([i,T,rs]);print(i,'rows',len(R),rs,'time',round(time.time()-start,2),flush=True)
 print(H,flush=True);json.dump(out,open('a50-rank9-zero4-csp.json','w'))
