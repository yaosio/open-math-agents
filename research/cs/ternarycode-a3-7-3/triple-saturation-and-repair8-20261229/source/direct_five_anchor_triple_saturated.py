"""Constructive no-triple/full branch with mandatory five anchors and exact max-coordinate shell."""
from direct_ternary_binary import *
from no_triple_lines import lines
from binary_count import xor2
def le_bits(C,a,b):
 # Binary a<=b; missing high bits are false; for each differing MSB forbid a=1,b=0.
 n=max(len(a),len(b));a=a+[-C.true]*(n-len(a));b=b+[-C.true]*(n-len(b));diff=[]
 for i in reversed(range(n)):
  C.add(*diff,-a[i],b[i]);diff.append(xor2(C,a[i],b[i]))
def build5(i,no):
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
  # This branch is required only if no size100 code with a full triple exists.
  # Then every completion of any selected d3 pair must have >=2 selected blockers.
  blockers={};count=0
  for a,b,c in lines():
   q=(a,b,c)
   if all(F[j] in X for j in q):C.add(*[-X[F[j]] for j in q])
   for j in range(3):
    x,y,z=F[q[j]],F[q[(j+1)%3]],F[q[(j+2)%3]]
    if y not in X or z not in X:continue
    if x not in blockers:
     V0=[X[w] for w in V if sum(a!=b for a,b in zip(w,x))<3];blockers[x]=C.count(V0,2)
    C.add(-X[y],-X[z],blockers[x]);count+=1
  print('missing triple completion gates',len(blockers),'pair implications',count,flush=True)
 tag=f'{i}-{int(no)}-triplesaturated';f=Path(f'/tmp/a373-direct-five-{tag}.cnf');C.dump(f);return f,C,X,V
if __name__=='__main__':
 i=int(sys.argv[1]);no=bool(int(sys.argv[2]));lim=int(sys.argv[3]);cad=sys.argv[4];f,C,X,V=build5(i,no);print(i,no,'words',len(V),'vars',C.n,'clauses',len(C.C),flush=True)
 pr=f.with_suffix('.drat');o=f.with_suffix('.out')
 t=time.monotonic()
 with o.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(pr)],stdout=z).returncode
 print('rc',rc,'seconds',time.monotonic()-t,flush=True)
 if rc==10:
  S={int(v) for l in o.read_text().splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0};W=[w for w,x in X.items() if x in S];assert len(W)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(W,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True)
