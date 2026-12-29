"""Constructive no-triple/full branch with mandatory five anchors and exact max-coordinate shell."""
from direct_ternary_binary import *
from no_triple_lines import lines
from binary_count import xor2
def le_bits(C,a,b):
 # Binary a<=b; missing high bits are false; for each differing MSB forbid a=1,b=0.
 n=max(len(a),len(b));a=a+[-C.true]*(n-len(a));b=b+[-C.true]*(n-len(b));diff=[]
 for i in reversed(range(n)):
  C.add(*diff,-a[i],b[i]);diff.append(xor2(C,a[i],b[i]))
def build5(i,no,swapcut=True):
 J=json.load(open('/tmp/a373-five-anchor-patterns.json'))
 W=[tuple(w) for w in J[i]['words']];assert not(no and J[i]['triangle'])
 V=[w for w in F if w in W or all(sum(a!=b for a,b in zip(w,v))>=3 for v in W)]
 if no:
  ban={tuple(3-x-y if x!=y else x for x,y in zip(a,b)) for a,b in combinations(W,2) if sum(x!=y for x,y in zip(a,b))==3};V=[w for w in V if w not in ban]
 C=CNF(0);X={w:C.var() for w in V}
 for w in W:C.add(X[w])
 exact(C,binsum(C,list(X.values())),100)
 shell=[w for w in V if sum(x!=0 for x in w)==3];D=binsum(C,[X[w] for w in shell]);ge(C,D,16)
 degrees=[binsum(C,[X[w] for w in shell if w[j]!=0]) for j in range(7)]
 ge(C,degrees[0],7)
 for j in range(1,7):le_bits(C,degrees[j],degrees[0])
 groups={}
 for w in V:
  for z in ball(w):groups.setdefault(z,[]).append(X[w])
 cl=set()
 for q in groups.values():cl.update(tuple(sorted((-x,-y))) for x,y in combinations(q,2))
 for q in sorted(cl):C.add(*q)
 for k,cap in [(1,38),(2,18),(3,6 if no else 9)]:
  for cc in combinations(range(7),k):
   gg={}
   for w in V:gg.setdefault(tuple(w[j] for j in cc),[]).append(X[w])
   for qq in gg.values():
    bits=binsum(C,qq);le(C,bits,cap)
    if k==1:ge(C,bits,24)
 if no:
  for a,b,c in lines():
   if all(F[j] in X for j in (a,b,c)):C.add(*[-X[F[j]] for j in (a,b,c)])
 # Existence WLOG: choose a 100-code and center maximizing d3 degree across all
 # codes. Any independent group of unused shell candidates compatible with the
 # selected shell must collectively have more outer blockers than its size.
 # These are existence-preserving (NOT hereditary exclusions of arbitrary codes).
 if swapcut:
  from collections import Counter
  hd=lambda a,b:sum(x!=y for x,y in zip(a,b))
  C0={w:{X[v] for v in shell if w!=v and hd(w,v)<3} for w in shell}
  C1={w:{X[v] for v in V if sum(x!=0 for x in v)>=4 and hd(w,v)<3} for w in shell}
  Q=[w for w in shell if w not in W];h=Counter()
  for w in Q:C.add(X[w],*C0[w],C.count(sorted(C1[w]),2))
  pairs=[]
  for a,b in combinations(Q,2):
   if hd(a,b)<3:continue
   N=C1[a]|C1[b];h[len(N)]+=1;pairs.append((len(N),a,b))
  # Add the strongest 800 pair rules, measured by the number of potential blockers.
  pairs.sort()
  for _,a,b in pairs[:800]:
   N=C1[a]|C1[b];S=C0[a]|C0[b]|{X[a],X[b]};C.add(*S,C.count(sorted(N),3));C.add(C.count(sorted(S),2),C.count(sorted(N),2))
  import heapq
  best=[]
  for a,b,c in combinations(Q,3):
   if min(hd(a,b),hd(a,c),hd(b,c))<3:continue
   N=C1[a]|C1[b]|C1[c];r=len(N)
   if len(best)<500:heapq.heappush(best,(-r,a,b,c))
   elif r< -best[0][0]:heapq.heapreplace(best,(-r,a,b,c))
  for _,a,b,c in best:
   N=sorted(C1[a]|C1[b]|C1[c]);S=sorted(C0[a]|C0[b]|C0[c]|{X[a],X[b],X[c]})
   for q in range(1,4):C.add(C.count(S,q),C.count(N,5-q))
  print('triple cuts',len(best),flush=True)
  print('global max-degree saturation shell literals',len(Q),'singleton blocker range',min(len(C1[w]) for w in Q),max(len(C1[w]) for w in Q),'pair pool',len(pairs),'added',min(800,len(pairs)),'union range',pairs[0][0],pairs[min(799,len(pairs)-1)][0],flush=True)
 tag=f'{i}-{int(no)}-maxdegree-strong';f=Path(f'/tmp/a373-direct-five-{tag}.cnf');C.dump(f);return f,C,X,V
if __name__=='__main__':
 i=int(sys.argv[1]);no=bool(int(sys.argv[2]));lim=int(sys.argv[3]);cad=sys.argv[4];f,C,X,V=build5(i,no);print(i,no,'words',len(V),'vars',C.n,'clauses',len(C.C),flush=True)
 pr=f.with_suffix('.drat');o=f.with_suffix('.out')
 t=time.monotonic()
 with o.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(pr)],stdout=z).returncode
 print('rc',rc,'seconds',time.monotonic()-t,flush=True)
 if rc==10:
  S={int(v) for l in o.read_text().splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0};W=[w for w,x in X.items() if x in S];assert len(W)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(W,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True)
