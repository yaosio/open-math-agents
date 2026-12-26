"""Create row and free-profile witnesses for the compressed terminal proof."""
import json,itertools,sys
from db_A_pair_gadget import decode,encode
from db_orbit_witness_gen import tree,pack,key
def gen(n):
 d=json.load(open(f'dbterminal-pruned-{n}-5.json'));q=d['core']['cycles'];nc=len(q)
 coreid={s:i for i,c in enumerate(q)for s in c}
 rows=sorted((key(s,n),s,z)for s,z in d['ordinary']);L=len(rows)
 keyid={a:j+nc for j,(a,s,z) in enumerate(rows)}
 def oid(s):return coreid[s] if s in coreid else keyid[key(s,n)]
 rank={coreid[0]:0}
 for r,(s,t)in enumerate(d['swaps'],1):
  assert oid(s) in rank and oid(t) not in rank
  rank[oid(t)]=r
 assert len(rank)==L+nc
 ranks=[L]*(L+nc);words=[];frees=[]
 for j,(k,s,z) in enumerate(rows):
  r=rank[j+nc];ranks[r]=j;packed=sum(v<<(3*a) for a,v in enumerate(z))
  if z==[1]*5:kind=0
  elif sum(abs(v-1) for v in z)==2:
   a=z.index(2);b=z.index(0);kind=1+5*a+b
  else:kind=26
  fw=0;w=decode(s,n)
  if 1<=kind<=25:
   for a in range(5):
    if a in w:e=w.index(a)
    else:
     i=w.index((a-1)%5);k2=n-1-w[::-1].index((a+1)%5)
     assert i<k2;e=n+i+n*k2
    assert e<256;fw|=e<<(8*a)
  word=s+(r<<24)+(kind<<40)+(packed<<46)
  words.append(word);frees.append(fw)
 B=f'OrbitRows{n}'
 for nm,ls,w in [('Packed',words,61),('Free',frees,40),('Ranks',ranks,16)]:
  with open(B+nm+'.lean','w')as f:
   f.write(f'import ChunkedFinite\nnamespace {B}\nopen ChunkedFinite\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 100000\ndef {nm.lower()} : Data := {tree(pack(ls,w))}\nend {B}\n')
 with open(B+'Data.lean','w')as f:
  f.write(f'''import {B}Packed
import {B}Free
import {B}Ranks
import OrbitWitness{n}
import FiveNumericChecks
namespace {B}
open ChunkedFinite FiveOrbitCertificate FiveNumericChecks FiveRawKey ChunkedRange FiveTableChoice
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
def N:Nat:={n-1}
def size:Nat:={L}
def total:Nat:={L+nc}
def row (j:Nat):Row:=
  let p:=digit packed 61 j
  ⟨p%16777216,OrbitWitness{n}.keyAt j,(p/2^24)%65536,(p/2^40)%64,p/2^46⟩
def rankSel (r:Nat):Nat:=digit ranks 16 r
def freeW (j:Nat):Nat:=digit free 40 j
def check (j:Nat):Bool:=
  let r:=row j
  (r.word<5^{n}) && (r.key==rawKey N 5 r.word) &&
  (j+1>=size || r.key<(row (j+1)).key) &&
  (r.rank<total) && (rankSel r.rank==j) &&
  (if r.kind=0 then r.key!=rawKey N 5 0
   else if r.kind<=25 then freeCode N r.word (freeW j)
   else true)
def rankCheck(r:Nat):Bool:=let j:=rankSel r; (j>=size || (row j).rank==r)
theorem probe128:checkRange check 0 128=true:=by decide
#print axioms probe128
end {B}
''')
 print(n,L,nc)
if __name__=='__main__':gen(int(sys.argv[1]))
