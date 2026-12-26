"""Direct witness indices for numbered joins and boundary obligations."""
import json,sys,itertools
from db_A_pair_gadget import encode,decode
from db_orbit_witness_gen import tree,pack,key
def gen(n):
 d=json.load(open(f'dbterminal-pruned-{n}-5.json'));original=d['ordinary'];m=5**(n-1)
 ordinary=sorted((key(s,n),s,z)for s,z in original);L=len(ordinary)
 corestates=sorted(map(int,d['core']['next']));ci={s:i for i,s in enumerate(corestates)};C=len(ci)
 corekeys=sorted({key(s,n)for s in corestates});ki={k:i for i,k in enumerate(corekeys)}
 oi={k:i for i,(k,s,z)in enumerate(ordinary)}
 def ref(s):return L+ci[s] if s in ci else oi[key(s,n)]
 def cover(s):
  k=key(s,n);return oi[k] if k in oi else L+ki[k]
 words=[];refs=[]
 for s,t in d['swaps']:
  words.append(s+(t<<24));refs.append(ref(s)+(ref(t)<<16))
 special=[j for j,(k,s,z)in enumerate(ordinary) if sum(abs(v-1)for v in z)>2]
 bw=[cover(s%m+b*m) for s in corestates for b in range(5)]
 for o in special:
  s=ordinary[o][1];w=decode(s,n)
  for i,a in enumerate(w):
   for b in range(5):
    p=5**(n-1-i);bw.append(cover(s-a*p+b*p))
 name=f'OrbitEdges{n}'
 for nm,ls,bits in [('Words',words,48),('Refs',refs,32),('Boundary',bw,16),('Special',special,16)]:
  with open(name+nm+'.lean','w')as f:
   f.write(f'import ChunkedFinite\nnamespace {name}\nopen ChunkedFinite\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 100000\ndef {nm.lower()} : Data := {tree(pack(ls,bits))}\nend {name}\n')
 with open(name+'Data.lean','w')as f:
  for nm in ['Words','Refs','Boundary','Special']:f.write(f'import {name}{nm}\n')
  f.write(f'''import OrbitCore{n}Data
namespace {name}
open ChunkedFinite FiveRawKey FiveNumericRegister Four Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
def N:Nat:={n-1}
def L:Nat:={L}
def C:Nat:={C}
def specialCount:Nat:={len(special)}
def edgeCount:Nat:={len(words)}
def boundaryCount:Nat:={len(bw)}
def x (i:Nat):Nat:=ChunkedFinite.digit words 48 i % 2^24
def y (i:Nat):Nat:=ChunkedFinite.digit words 48 i / 2^24
def xr(i:Nat):Nat:=ChunkedFinite.digit refs 32 i % 2^16
def yr(i:Nat):Nat:=ChunkedFinite.digit refs 32 i / 2^16
def okRef (w j:Nat):Bool:=
  if j < L then rawKey N 5 w==OrbitWitness{n}.keyAt j
  else j-L < C && w==OrbitCore{n}.word (j-L)
def rank(j:Nat):Nat:=if j<L then (OrbitRows{n}.row j).rank else OrbitCore{n}.rank (j-L)
def color(j a:Nat):Nat:=
  if j<L then
    let r:=OrbitRows{n}.row j
    if r.kind=0 then 1 else
      if r.kind<=25 then 1+(if a=((r.kind-1)/5)%5 then 1 else 0)-(if a=(r.kind-1)%5 then 1 else 0)
      else r.packed / 8^a %8
  else OrbitCore{n}.color (j-L) a
def check(i:Nat):Bool:=
  x i<5^(N+1) && y i<5^(N+1) &&
    okRef (x i) (xr i) && okRef (y i) (yr i) &&
    rank (xr i)<i+1 && rank (yr i)==i+1 &&
    x i%5^N==y i%5^N &&
    (List.range 5).all (fun a=>color (yr i) a+(if a=(y i/5^N+1)%5 then 1 else 0)==
      color (xr i) a+(if a=(x i/5^N+1)%5 then 1 else 0))
def specialAt(i:Nat):Nat:=ChunkedFinite.digit special 16 i
def boundaryWord(i:Nat):Nat:=
  if i<C*5 then (OrbitCore{n}.word (i/5))%5^N+(i%5)*5^N
  else
    let j:=i-C*5
    let w:=(OrbitRows{n}.row (specialAt (j/(5*(N+1))))).word
    let p:=j/5%(N+1)
    let power:=5^(N-p)
    w-(w/power%5)*power+(j%5)*power
def bcheck(i:Nat):Bool:=
  let j:=ChunkedFinite.digit boundary 16 i
  j<{L+len(ki)} && rawKey N 5 (boundaryWord i)==OrbitWitness{n}.keyAt j
def iterate (w:Nat):Nat→Nat | 0=>w | e+1=>stepCode N (iterate w e)
def specialCheck(i:Nat):Bool:=
  let j:=specialAt (i/(5*(N+1)))
  let w:=iterate (OrbitRows{n}.row j).word (i%(5*(N+1)))
  let aug:=fun a=>((List.range (N+1)).filter (fun p=>FiveRawKey.digit N 5 w p==a)).length+color j a
  ((List.range 5).map (color j)).sum==5 &&
  (List.range 5).all(fun a=>aug a<=N+1 && 2<=aug a+aug ((a+1)%5) && aug a+aug ((a+1)%5)<=N+3)
theorem edgeProbe:checkRange check 0 128=true:=by decide
theorem boundaryProbe:checkRange bcheck 0 128=true:=by decide
theorem specialProbe:checkRange specialCheck 0 32=true:=by decide
#print axioms edgeProbe
end {name}
'''.replace(' Four Finset','').replace('.all(fun','.all (fun').replace('r.kind<=25','r.kind ≤ 25').replace('a==','a == ').replace('x i%','x i % ').replace('==y i',' == y i'))
 print(n,len(words),len(bw),len(special))
if __name__=='__main__':gen(int(sys.argv[1]))
