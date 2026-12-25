"""Exact projection + finite gap-language types for three inserted symbols.
Gap state is the set of distinct-letter subsequences; only 53 reachable
types, 47 Pareto-minimal (length vs feature inclusion). Interval cuts use
features A,AB,B,ABC,BC,C, avoiding seven ordered slots per gap.
"""
import sys,time,itertools,collections
from pathlib import Path
import numpy as np
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
from single_insert import dp
from two_insert import all_dp
from interval_subsumption import minimal
from gap_prefix_counter import build as prefix_counter
from two_insert_gap import cuts as pair_cuts

def catalog():
 P=[x for k in range(1,4)for x in itertools.permutations(range(3),k)];idx={p:i for i,p in enumerate(P)}
 def ext(s,c):
  out=s|(1<<idx[(c,)])
  for p,i in idx.items():
   if s>>i&1 and c not in p:out|=1<<idx[p+(c,)]
  return out
 R={0:()};Q=[0]
 for s in Q:
  for c in range(3):
   t=ext(s,c)
   if t not in R:R[t]=R[s]+(c,);Q.append(t)
 K=[]
 for s,w in sorted(R.items(),key=lambda p:(len(p[1]),-p[0].bit_count())):
  if not any(s&t==s for t in K):K.append(s)
 return P,idx,[(s,R[s])for s in K]
FEATURES,FI,TYPES=catalog();NF=len(FEATURES)
def solve(seq,special,target,budget=50000,roundcap=100):
 st=time.monotonic();alphabet=sorted(set(seq)-set(special));base=[x for x in seq if x in alphabet];L=len(base);M=(1<<len(alphabet))-1;span=L+1
 D=all_dp(base,alphabet);R=dp(base[::-1],alphabet)
 if D[0,M]>L:return False,None,'base impossible'
 rows=[]
 for S in range(M+1):
  rest=M^S;T=rest
  while True:
   rest2=rest^T;U=rest2
   while True:
    V=rest2^U;f=int(D[0,S]);g=L-R[V]
    if f>g:return False,None,'base impossible'
    rows.append((f,g,T,U))
    if U==0:break
    U=(U-1)&rest2
   if T==0:break
   T=(T-1)&rest
 arr=np.array(rows,dtype=np.int32);lo,hi,T,U=arr.T
 def intmask(a,b):
  a=max(0,int(a));b=min(L,int(b));return ((1<<(b-a+1))-1)<<a if a<=b else 0
 P=IDPool();F=CNF();X=np.array([[P.id(('feature',g,c))for c in range(NF)]for g in range(span)],dtype=np.int32);O=[[P.id(('cost',g,j))for j in range(7)]for g in range(span)]
 # Feature subsets are allowed: a type's shortest representative may
 # realize additional features, harmless for monotone reachability.
 # Compute the exact minimum cost to realize any feature subset via SOS DP.
 costs=[8]*(1<<NF);represent=[None]*(1<<NF)
 for z,w in TYPES:costs[z]=len(w);represent[z]=w
 for bit in range(NF):
  for z in range(1<<NF):
   if not z>>bit&1 and costs[z|1<<bit]<costs[z]:
    costs[z]=costs[z|1<<bit];represent[z]=represent[z|1<<bit]
 rules=[]
 for z in range(1,1<<NF):
  v=costs[z]
  if any(costs[z^(1<<i)]==v for i in range(NF)if z>>i&1):continue
  rules.append((z,v))
 assert all(max([v for q,v in rules if q&z==q]+[0])==costs[z]for z in range(1<<NF))
 print('minimal feature-cost implications',len(rules),flush=True)
 for g in range(span):
  for z,v in rules:F.append([-int(X[g,c])for c in range(NF)if z>>c&1]+[O[g][v-1]])
  for c in range(1,7):F.append([-O[g][c],O[g][c-1]])
  for c,p in enumerate(FEATURES):
   if len(p)>1:
    for j in range(len(p)):F.append([-int(X[g,c]),int(X[g,FI[p[:j]+p[j+1:]]])])
 K=target-L
 if K<0:return False,None,'base too long'

 W=set((int(D[0,S]),L-R[M^S])for S in range(M+1));small=[]
 for a,b in sorted(W,key=lambda p:p[1]-p[0]):
  if not any(a<=c and d<=b for c,d in small):small.append((a,b))
 for a,b in small:
  for c in range(3):F.append(list(map(int,X[a:b+1,FI[(c,)]])))
 PC=prefix_counter(F,P,O,K,[(a,b,7)for a,b in small])
 # All three two-symbol projections must already be complete. The exact
 # pair-gap interval clauses are necessary on the shared base and can
 # be translated directly to our feature variables A,B,AB,BA.
 C2,I2=pair_cuts(base,alphabet)
 if C2 is None:return False,None,'pair projection impossible'
 for a,b in itertools.combinations(range(3),2):
  fs=(FI[(a,)],FI[(b,)],FI[(a,b)],FI[(b,a)])
  for z0 in C2:
   z=z0;cl=[]
   while z:
    bit=z&-z;z^=bit;i=bit.bit_length()-1;cl.append(int(X[i%span,fs[i//span]]))
   F.append(cl)
 print('exact pair-cut prerequisites',len(C2)*3,flush=True)

 print('special',special,'base',L,'budget',K,'types',len(TYPES),'vars',F.nv,'clauses',len(F.clauses),flush=True)
 G=[[]for _ in range(span)];g=0
 for x in seq:
  if x in special:G[g].append(special.index(x))
  else:g+=1
 present=set()
 prefix_used=0
 for g,row in enumerate(G):
  f=0
  for i,p in enumerate(FEATURES):
   it=iter(row)
   if all(any(v==c for v in it)for c in p):f|=1<<i
  options=[i for i,(s,w)in enumerate(TYPES)if s&f==f]
  j=min(options,key=lambda i:len(TYPES[i][1]))
  s,w=TYPES[j]
  for c in range(NF):
   if s>>c&1:present.add(int(X[g,c]))
  present.update(O[g][:len(w)]);prefix_used+=len(w);present.update(PC[g][:prefix_used])
 phases=[int(x)if int(x)in present else -int(x)for x in X.flat]+[x if x in present else -x for r in O+PC for x in r]
 perms=list(itertools.permutations(range(3)));learned=set()
 def faults(Z):
  nxt=np.full((span+1,NF),span,dtype=np.int32)
  for p in range(L,-1,-1):
   nxt[p]=nxt[p+1]
   for c in range(NF):
    if int(X[p,c])in Z:nxt[p,c]=p
  raw=set();total=0
  for a,b,c in perms:
   A,B,C=FI[(a,)],FI[(b,)],FI[(c,)];AB,BC,ABC=FI[(a,b)],FI[(b,c)],FI[(a,b,c)]
   p=nxt[lo,A];bp=np.maximum(p+1,D[np.minimum(p,L),T]);bp=np.minimum(bp,span)
   q=nxt[bp,B];q=np.minimum(q,np.where(T==0,nxt[lo,AB],span))
   cp=np.maximum(q+1,D[np.minimum(q,L),U]);cp=np.minimum(cp,span)
   sink=nxt[cp,C];sink=np.minimum(sink,np.where(U==0,nxt[bp,BC],span));sink=np.minimum(sink,np.where((T==0)&(U==0),nxt[lo,ABC],span))
   fail=sink>hi;total+=int(np.count_nonzero(fail))
   # Earlier A, earlier AB completion in same or later gap, or sink
   # via ABC (both middles empty), BC (last middle empty), or C.
   f=lo[fail];g=hi[fail];p0=np.minimum(p[fail]-1,g);q0=np.minimum(q[fail]-1,g);b0=bp[fail];c0=cp[fail]
   ra=np.stack((f,p0,np.where(T[fail]==0,f,span),q0,b0,q0,
                np.where((T[fail]==0)&(U[fail]==0),f,span),g,
                np.where(U[fail]==0,b0,span),g,c0,g),axis=1)
   for row in np.unique(ra,axis=0):
    I=[intmask(*row[j:j+2])for j in range(0,12,2)]
    for aa,bb,cc in perms:
     fs=(FI[(aa,)],FI[(aa,bb)],FI[(bb,)],FI[(aa,bb,cc)],FI[(bb,cc)],FI[(cc,)])
     m=0
     for x,k in zip(I,fs):m|=x<<(k*span)
     raw.add(m)
  return total,raw
 with Solver(name='cadical195',bootstrap_with=F)as s:
  s.set_phases(phases)
  for it in range(roundcap):
   s.conf_budget(budget);q=s.solve_limited()
   if q is not True:return q,None,('rounds',it,'learned',len(learned),'seconds',time.monotonic()-st)
   Z={v for v in s.get_model()if v>0};bad,raw=faults(Z)
   if bad==0:
    W=[]
    for g in range(span):
     z=sum(1<<c for c in range(NF)if int(X[g,c])in Z);W.extend(special[x]for x in represent[z])
     if g<L:W.append(base[g])
    assert len(W)<=target and dp(W,sorted(set(seq)))[-1]<=len(W)
    return True,W,('rounds',it,'learned',len(learned),'seconds',time.monotonic()-st)
   raw-=learned
   assert raw
   # All cuts valid; subsume within each batch. Limit only effort, not
   # mathematical obligations: next model is checked against ALL partitions.
   if len(raw)>50000:raw=set(sorted(raw,key=lambda x:(x.bit_count(),x))[:50000])
   ms=minimal(raw,span,NF)
   for z in ms:
    learned.add(z);cl=[]
    while z:
     v=(z&-z).bit_length()-1;z^=1<<v;cl.append(int(X[v%span,v//span]))
    s.add_clause(cl)
   if it%5==0:print('round',it,'bad partitions/orders',bad,'raw',len(raw),'minimal',len(ms),'total',len(learned),'sec',time.monotonic()-st,flush=True)
 return None,None,('round cap',roundcap,'learned',len(learned),'seconds',time.monotonic()-st)
if __name__=='__main__':
 src=sys.argv[1];target=int(sys.argv[2]);sp=list(map(int,sys.argv[3:6]));budget=int(sys.argv[6])if len(sys.argv)>6 else 50000
 w=list(map(int,Path(src).read_text().split()));r,W,I=solve(w,sp,target,budget)
 print('RESULT',src,sp,target,r,I,flush=True)
 if W:
  out='types-'+Path(src).stem+'-'+''.join(chr(x+64)for x in sp)+'-'+str(len(W))+'.txt';Path(out).write_text(' '.join(map(str,W))+'\n');print(out)
  if len(W)<=100:Path('answer-triple-types.txt').write_text(' '.join(map(str,W))+'\n')
