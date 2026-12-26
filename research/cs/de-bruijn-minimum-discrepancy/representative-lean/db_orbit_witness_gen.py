"""Certificates provide direct indices into sorted representative tables.
No hash lookup is evaluated by Lean; a classical witness index is
defined from unique certified keys."""
import json,sys
from db_A_pair_gadget import decode,encode
def key(s,n):
 w=decode(s,n);ds=[(w[-1]-w[0]-1)%5]+[(w[i-1]-w[i])%5 for i in range(1,n)]
 return min(encode(ds[i:]+ds[:i])for i in range(n))
def pack(vals,bits,chunk=64):
 out=[]
 for i in range(0,len(vals),chunk):
  x=0
  for j,v in enumerate(vals[i:i+chunk]):
   assert 0<=v<1<<bits;x|=v<<(j*bits)
  out.append(x)
 return out
def tree(ls):
 if len(ls)==1:return f'.leaf {ls[0]}'
 h=len(ls)//2;return f'.node {h} ({tree(ls[:h])}) ({tree(ls[h:])})'
def gen(n):
 d=json.load(open(f'dbterminal-pruned-{n}-5.json'))
 ordinary=sorted((key(s,n),s,z)for s,z in d['ordinary'])
 L=len(ordinary);core={}
 for s in d['core']['next']:core.setdefault(key(int(s),n),int(s))
 K=sorted(core.items());keys=[a for a,_,_ in ordinary]+[a for a,s in K]
 inv={a:j for j,a in enumerate(keys)};assert len(inv)==len(keys)
 import itertools
 W=[inv[key(encode(w),n)]for w in itertools.product(range(3),repeat=n)]
 p=f'OrbitWitness{n}.lean';obj={'keys':keys,'witness':W,'ordinary':ordinary,'core':K}
 json.dump(obj,open(f'db-orbit-witness-{n}.json','w'))
 with open(p,'w')as f:
  f.write(f'''import FiveRawKey
import ChunkedRange
import ChunkedFinite
namespace OrbitWitness{n}
open FiveRawKey ChunkedRange ChunkedFinite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
def keys : Data := {tree(pack(keys,24))}
def witnesses : Data := {tree(pack(W,16))}
def keyAt(i:Nat):Nat:=digit keys 24 i
def witnessAt(i:Nat):Nat:=digit witnesses 16 i
def cover(i:Nat):Bool:=let j:=witnessAt i; (j<{len(keys)}) && (keyAt j==rawKey {n-1} 3 i)
theorem check256:checkRange cover 0 256=true:=by decide
theorem check1024:checkRange cover 0 1024=true:=by decide
#print axioms check1024
end OrbitWitness{n}
'''.replace(':=digit',' := ChunkedFinite.digit'))
 print(n,L,len(K),len(W))
if __name__=='__main__':gen(int(sys.argv[1]))
