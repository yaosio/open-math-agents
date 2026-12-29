"""Exact necessary capacity filter for high-full patterns before literal assignment."""
from itertools import product,permutations
from collections import Counter
import json,sys,time
T=list(product(range(3),repeat=4));ti={y:i for i,y in enumerate(T)}
N=[{j for j,z in enumerate(T) if sum(a!=b for a,b in zip(y,z))==1} for y in T]
B=[s|{i} for i,s in enumerate(N)]
from itertools import combinations
SL=[]
for k,cap in ((1,38),(2,18),(3,9)):
 for cc in combinations(range(4),k):
  for ss in product(range(3),repeat=k):
   SL.append(({i for i,y in enumerate(T) if all(y[j]==s for j,s in zip(cc,ss))},cap))

# Integer extras after anchor zero (known outside full set).
def bounds(S,t):
 base=[3 if i in S else int(i==0) for i in range(81)]
 slack=[27-7*base[i]-sum(base[j] for j in N[i]) for i in range(81)]
 if min(slack)<0:return -1,None
 U=[0 if i in S else min(2-base[i],slack[i]//7) for i in range(81)]
 for i in range(81):
  for j in N[i]:U[j]=min(U[j],slack[i])
 # Slice caps at every fixed one or two coordinates and local balls.
 cons=[]
 for i in range(81):
  # Max number of extra words in each ball ignoring all other balls, respecting own coefficient7.
  limit=max((k+min(sum(U[j] for j in N[i]),slack[i]-7*k) for k in range(U[i]+1)),default=0)
  cons.append((B[i],limit))
 # Necessary published shortening caps; fixed3-coord slice is length4 max9.
 for Q,cap in SL:
  lim=cap-sum(base[i] for i in Q)
  if lim<0:return -1,None
  cons.append((Q,lim))
 # A disjoint collection of groups gives additive reductions; greedy packing of disjoint
 # active positions is a valid upper bound, even when not optimal.
 active={i for i,u in enumerate(U) if u};total=sum(U)
 choices=[]
 for Q,lim in cons:
  V=Q&active;gain=sum(U[i] for i in V)-lim
  if gain>0:choices.append((gain,V))
 left=active.copy()
 for gain,V in sorted(choices,key=lambda x:-x[0]):
  if V<=left:total-=gain;left-=V
 return total,U
if __name__=='__main__':
 t=int(sys.argv[1]);target=99-3*t;hist=Counter();out=[];rows=0;weighted=0;start=time.monotonic()
 for l in open(f'/tmp/a373-full{t}-layer-join-reps.txt'):
  a,b,c,w=map(int,l.split());Q={i for i in range(81) if (a,b,c)[i//27]>>(i%27)&1}
  ub,U=bounds(Q,t);hist[ub]+=w;rows+=1
  if ub>=target:out.append(l);weighted+=w
 open(f'/tmp/a373-full{t}-extra-screen-reps.txt','w').writelines(out)
 print(t,'rows',rows,'remain',len(out),'weighted',weighted,'target',target,'seconds',time.monotonic()-start,'hist',sorted(hist.items()),flush=True)
