from itertools import product,permutations,combinations
from cnf_counter import CNF
import sys
W=list(product(range(3),repeat=6));ix={x:i for i,x in enumerate(W)};H=[x for x in W if sum(x)%3==0];d=lambda a,b:sum(x!=y for x,y in zip(a,b));L=[{tuple(map(int,x)) for x in l.split()} for l in open('/tmp/a373-twozero33.txt')];case=int(sys.argv[1]);A=L[0];B=L[case];assert A.isdisjoint(B) and len(A)==len(B)==33
S=[x for x in W if min(d(x,y) for y in A|B)>=2];C=CNF(len(S));idx={w:i for i,w in enumerate(S,1)}
for i,j in combinations(range(len(S)),2):
 if d(S[i],S[j])<3:C.add(-i-1,-j-1)
# Each size34 six-trit code cannot have a zero-sum fiber of size31 or larger by previously verified outlier lemmas.
parts=[[i for i,w in enumerate(S,1) if sum(w)%3==s] for s in range(3)];C.atmost(parts[0],30)
# Use exact small maximum of the 18/24 outside candidates; no hard graph search needed.
T=parts[1]+parts[2];adj=[sum(1<<j for j,y in enumerate(T) if i!=j and d(S[x-1],S[y-1])>=3) for i,x in enumerate(T)];best=0

def mc(P,s):
 global best
 best=max(best,s)
 while P:
  if s+P.bit_count()<=best:return
  x=P&-P;P-=x;mc(P&adj[x.bit_length()-1],s+1)
mc((1<<len(T))-1,0);C.atmost(T,best)
print('case',case,'candidates',len(S),'parity sizes',list(map(len,parts)),'outside exact max',best,flush=True)
C.exact_groups([[C.count(parts[0],i) for i in range(1,31)],[C.count(T,i) for i in range(1,best+1)]],34)
# Every pair-preserving Hamming isometry (even interchanging A and B) preserves the third-slice problem.
stab=[]
for p in permutations(range(6)):
 R=[tuple(w[i] for i in p) for w in A];Q=[tuple(w[i] for i in p) for w in B]
 for t in A|B:
  def go(w):return tuple((a+b)%3 for a,b in zip(w,t))
  a={go(w) for w in R};b={go(w) for w in Q}
  if (a==A and b==B) or (a==B and b==A):stab.append([idx[go(tuple(w[i] for i in p))] for w in S])
print('pair stabilizer',len(stab),flush=True)
for perm in stab:
 e=C.true
 for x,y in enumerate(perm,1):
  if x==y:continue
  C.add(-e,x,-y);z=C.var();C.add(-z,e);C.add(-z,-x,y);C.add(-z,x,-y);C.add(-e,-x,-y,z);C.add(-e,x,y,z);e=z
fn=f'/tmp/a373-two33-{case}.cnf';C.dump(fn);open(fn+'.words','w').write('\n'.join(''.join(map(str,w)) for w in S)+'\n');print('cnf',C.n,len(C.C),flush=True)
