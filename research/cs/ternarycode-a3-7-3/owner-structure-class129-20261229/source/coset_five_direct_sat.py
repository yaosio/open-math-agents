"""Exact five-coset SAT: distance and occupancy, spectral-survivor table,
support-five hole and local Hall cuts, kernel translation lex symmetry."""
from coset_five_hall_constraints import *
from coset_five_fullstar_hall import cuts,dot,hd
from coset_five_weighted import V4,W,D,check,graph
from binary_count import binsum,exact,xor2,and2
from cnf_counter import CNF
import subprocess,time,sys,glob
from pathlib import Path
def spectral_survivors(T,s,i):
 A,lo=counts_holes(T,s);C=A
 # Each PSD certificate valid for all occupancy vectors in the same family,
 # regardless of which rows were used to optimize it; independently check
 # PSD via exact check() and only keep rows with nonpositive residual.
 names=['/tmp/a373-coset-five-weighted-127-181.json','/tmp/a373-coset-five-signed-146,129.json','/tmp/a373-coset-five-hall-146,129,190.json','/tmp/a373-coset-five-tailored.json']
 names+=glob.glob('/tmp/a373-coset-five-strong-203*.json')+glob.glob('/tmp/a373-coset-five-hall-20*.json')
 E=graph(T,s)
 for name in names:
  if not Path(name).exists():continue
  for r in json.load(open(name)):
   if r['i']!=i or not r.get('exact_psd'):continue
   assert [(a,b,list(map(int,u))) for a,b,u in E]==[(a,b,u) for a,b,u in r['edges']]
   ww=np.array(r['weights']);ds=np.array(r['diagonal']);_,mins,ok=check(C[:1],E,ww,ds,r['den']);assert ok and mins==r['mins']
   Q=np.zeros((5,5),dtype=np.int64)
   for k,(a,b,u) in enumerate(E):Q[a,b]+=ww[k];Q[b,a]+=ww[k]
   z=np.einsum('ij,jk,ik->i',C,Q,C)-(C*(81-C))@ds;C=C[z<=0]
   if not len(C):return C
 print('occupancy original',len(A),'surviving',len(C),flush=True);return C
def orlit(C,q):
 if not q:return -C.true
 if len(q)==1:return q[0]
 z=C.var();C.add(-z,*q)
 for v in q:C.add(z,-v)
 return z
def bdd(C,bits,patterns):
 memo={}
 def rec(d,P):
  if not P:return -C.true
  if d==len(bits):return C.true
  key=(d,tuple(P))
  if key in memo:return memo[key]
  lo=rec(d+1,tuple(x[1:] for x in P if not x[0]));hi=rec(d+1,tuple(x[1:] for x in P if x[0]))
  if lo==hi:return lo
  z=C.var();b=bits[d];C.add(b,-z,lo);C.add(b,z,-lo);C.add(-b,-z,hi);C.add(-b,z,-hi);memo[key]=z
  return z
 return rec(0,tuple(sorted(set(patterns))))
def build(i,lexmode):
 J=json.load(open('/tmp/a373-coset-five-normalization.json'));r=J[i];T=base+[tuple(r['type'])];s=tuple(r['s']);H=np.array([P[j] for j in s]).T;S=W@H.T%3
 V=[tuple(map(int,w)) for w in W if tuple(S[sum(int(a)*3**(6-j) for j,a in enumerate(w))]) in T];assert len(V)==405
 C=CNF(0);X={w:C.var() for w in V};A=spectral_survivors(T,s,i)
 if not len(A):C.add()
 else:
  groups=[[X[w] for w in V if tuple(np.array(w)@H.T%3)==u] for u in T];assert all(len(g)==81 for g in groups)
  bits=[binsum(C,g) for g in groups];allbits=[z for b in bits for z in b]
  PATS=[tuple((int(a)>>k)&1 for a,b in zip(row,bits) for k in range(len(b))) for row in A];C.add(bdd(C,allbits,PATS))
  exact(C,binsum(C,list(X.values())),100)
 # pair exclusions exact
 for a,b in combinations(V,2):
  if hd(a,b)<3:C.add(-X[a],-X[b])
 # globally valid slice caps for fixed one/two/three coordinates
 from binary_count import le,ge
 for k,cap in [(1,38),(2,18),(3,9)]:
  for cc in combinations(range(7),k):
   G={}
   for w in V:G.setdefault(tuple(w[j] for j in cc),[]).append(X[w])
   for q in G.values():
    if len(q)>cap:le(C,binsum(C,q),cap)
    if k==1:ge(C,binsum(C,q),24)
 # fixing a word at zero is valid by translation within H's kernel
 C.add(X[(0,)*7]);L=[tuple(map(int,w)) for w in W[np.all(S==0,axis=1)] if any(w)]
 if lexmode=='basis':
  bas=[];span={(0,)*7}
  for w in L:
   if w in span:continue
   bas.append(w);span={tuple((a+k*b)%3 for a,b in zip(x,w)) for x in span for k in range(3)}
   if len(span)==81:break
  L=[tuple(k*x%3 for x in w) for w in bas for k in (1,2)]
 elif lexmode=='none':L=[]
 for z in L:
  p=C.true
  for w in V:
   a=X[w];b=X[tuple((x+y)%3 for x,y in zip(w,z))]
   if a==b:continue
   C.add(-p,a,-b);p=and2(C,p,-xor2(C,a,b))
 # projection occupancy variables for support-five forms, nearest holes.
 holes=0;local=0;hall=cuts(T,s)
 for v in P:
  coeff=[dot(v,P[j]) for j in s];tail=[j for j in range(7) if coeff[j]]
  if len(tail)!=5:continue
  G={}
  for w in V:G.setdefault(tuple(w[j] for j in tail),[]).append(X[w])
  Z={t:orlit(C,q) for t,q in G.items()}
  for c in range(3):
   if not any(dot(v,u)==c for u in T):continue
   for z,lit in Z.items():
    r=sum(a*coeff[j] for a,j in zip(z,tail))%3
    if r==c:continue
    Q=[]
    for k,j in enumerate(tail):
     w=list(z);w[k]=(w[k]+(c-r)*coeff[j])%3;Q.append(-Z.get(tuple(w),-C.true))
    C.add(-lit,*Q);holes+=1
  # exact full-star Hall constraints, fixed negative axis
  for rule in hall:
   if tuple(rule['v'])!=v or rule['kind']!='hall':continue
   c=rule['c'];r=dot(v,T[rule['out']]);k=rule['k']
   for z in product(range(3),repeat=5):
    if sum(a*coeff[j] for a,j in zip(z,tail))%3!=c:continue
    E=[]
    for j,l in enumerate(tail):
     w=list(z);w[j]=(w[j]+(r-c)*coeff[l])%3;E.append(tuple(w))
    Q=[]
    for j in rule['axes']:
     w=list(E[j]);w[k]=(w[k]-(r-c)*coeff[tail[k]])%3;Q.append(-Z.get(tuple(w),-C.true))
    C.add(*[-Z.get(y,-C.true) for y in E],*Q);local+=1
 f=Path(f'/tmp/a373-coset-five-direct-{i}-{lexmode}.cnf');C.dump(f)
 print('class',i,'words',len(V),'vars',C.n,'clauses',len(C.C),'translations',len(L),'holes',holes,'Hall cuts',local,flush=True)
 return f,C,X,V
if __name__=='__main__':
 i=int(sys.argv[1]);mode=sys.argv[2];lim=int(sys.argv[3]);cad=sys.argv[4];f,C,X,V=build(i,mode);p=f.with_suffix('.drat');o=f.with_suffix('.out');t=time.monotonic()
 with o.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(p)],stdout=z).returncode
 print('rc',rc,'seconds',time.monotonic()-t,flush=True)
 if rc==10:
  M={int(v) for l in o.read_text().splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0};S=[w for w in V if X[w] in M]
  assert len(S)==100 and all(hd(a,b)>=3 for a,b in combinations(S,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in S)+'\n');print('ANSWER VERIFIED',flush=True)
