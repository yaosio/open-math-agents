from adaptive_charge_probe import *
from fast_projection import cuts,ideals
from known_quick import known
from static_quick import static
from projection_bound import induced

def exact_charge(P,D,U,k,c):
 B=below(P);S=((1<<len(P))-1)&~(D|U);vs=list(bits(S))
 # If no potential new charge, skip enumeration.
 X=[x for x in bits(D) if P[x]&S and not P[x]&D]
 Y=[y for y in bits(U) if B[y]&S and not B[y]&U]
 if not X and not Y:return c
 Q=induced(P,S);BB=below(Q);j=k-D.bit_count();m=len(Q)
 best=len(X)+len(Y)
 for L in ideals(BB,j-1)[j-1]:
  Lg=sum(1<<vs[i]for i in bits(L));R=S&~Lg
  for e in bits(R):
   if B[e]&R:continue
   Lo=D|Lg;Hi=U|(R&~(1<<e))
   v=sum(not(P[x]&~Hi)for x in X)+sum(not(B[y]&~Lo)for y in Y)
   if v==0:return c
   best=min(best,v)
 return c+best

if __name__=='__main__':
 G=json.load(gzip.open(sys.argv[1],'rt'));rng=random.Random(16);N=int(sys.argv[2]);A=[r for _,_,r in G['nodes'] if r['rule'][0]=='branch'];stats=collections.Counter();examples=[];t=time.monotonic()
 for r in rng.sample(A,min(N,len(A))):
  P=tuple(r['P']);k=r['k'];v=r['b']+1;hit=False;improved=False
  for D,U,S,j,c in cuts(P,k,4):
   if not D and not U:continue
   b=exact_charge(P,D,U,k,c)
   if b<=c:continue
   stats['improved cuts']+=1;stats['extra']+=b-c
   Q=induced(P,S);z=known(Q,j)
   if z is None:z=static(Q,j)
   if z+c<v<=z+b:
    stats['newly closed cuts']+=1;hit=True
    if len(examples)<10:examples.append((P,k,v,D,U,c,b,Q,j,z))
   improved=True
  stats['states']+=1
  if improved:stats['improved states']+=1
  if hit:stats['newly closed states']+=1
 print(dict(stats),'sec',round(time.monotonic()-t,2));print('examples',examples)
