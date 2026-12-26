"""Small explicit core table: numeric states sorted, links indexed;
core cycles get their numbered terminal rank. Each core row carries
a bounded power witness from its cycle root."""
import json,sys
from db_orbit_witness_gen import tree,pack,key
def gen(n):
 d=json.load(open(f'dbterminal-pruned-{n}-5.json'));cy=d['core']['cycles'];nc=len(cy);L=len(d['ordinary']);M=L+nc
 coreid={s:i for i,q in enumerate(cy)for s in q}
 ordinary=sorted((key(s,n),s,z)for s,z in d['ordinary'])
 keyid={a:j+nc for j,(a,s,z)in enumerate(ordinary)}
 def oid(s):return coreid[s] if s in coreid else keyid[key(s,n)]
 rank={coreid[0]:0}
 for r,(s,t)in enumerate(d['swaps'],1):rank[oid(t)]=r
 cp={int(s):t for s,t in d['core']['next'].items()};inv={v:s for s,v in cp.items()};zs={int(s):z for s,z in d['core']['buffers'].items()}
 states=sorted(cp);ind={s:i for i,s in enumerate(states)};C=len(states);m=5**(n-1)
 pos={s:(ind[q[0]],j) for q in cy for j,s in enumerate(q)}
 vals=[];coresel=[C]*M
 for i,s in enumerate(states):
  r=rank[coreid[s]];start,j=pos[s];coresel[r]=start
  t=s%m*5+(s//m+1)%5
  z=sum(a<<(3*j) for j,a in enumerate(zs[s]))
  fields=[(s,24),(ind[cp[s]],10),(ind[inv[s]],10),(ind[t],10),(r,16),(z,15),(start,10),(j,10)]
  p=0;off=0
  for a,w in fields:
   assert a<1<<w;p|=a<<off;off+=w
  vals.append(p)
 reps={}
 for s in states:reps.setdefault(key(s,n),ind[s])
 reps=[i for _,i in sorted(reps.items())]
 name=f'OrbitCore{n}Data'
 with open(name+'.lean','w')as f:
  f.write(f'''import OrbitRows{n}Data
import FiveNumericRegister
import FiveCoreCycles
namespace OrbitCore{n}
open FiveRegister FiveRawKey FiveFastDecode FiveNumericRegister FiveNumericChecks FiveOrbitCertificate ChunkedRange ChunkedFinite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
def count:Nat:={C}
def N:Nat:={n-1}
def rows:Data:={tree(pack(vals,105))}
def rootIndices:Data:={tree(pack(coresel,10))}
def keyRepresentatives:Data:={tree(pack(reps,10))}
def keyCount:Nat:={len(reps)}
def field(i off width:Nat):Nat:=(ChunkedFinite.digit rows 105 i / 2^off)%2^width
def word(i:Nat):Nat:=field i 0 24
def next(i:Nat):Nat:=field i 24 10
def prev(i:Nat):Nat:=field i 34 10
def fIndex(i:Nat):Nat:=field i 44 10
def rank(i:Nat):Nat:=field i 54 16
def packed(i:Nat):Nat:=field i 70 15
def start(i:Nat):Nat:=field i 85 10
def pos(i:Nat):Nat:=field i 95 10
def color(i a:Nat):Nat:=packed i / 8^a %8
def hist(i a:Nat):Nat:=((List.range (N+1)).filter(fun j=>FiveRawKey.digit N 5 (word i) j==a)).length
def aug(i a:Nat):Nat:=hist i a+color i a
def safe(i:Nat):Bool:=
  ((List.range 5).map (color i)).sum==5 &&
  (List.range 5).all (fun a=>aug i a<=N+1 &&
    2<=aug i a+aug i ((a+1)%5) && aug i a+aug i ((a+1)%5)<=N+3)
def valid(i:Nat):Bool:=
  word (next i)/5==word i%5^N &&
  (List.range 5).all (fun a=> (color (next i) a + (if a=word (next i)%5 then 1 else 0))==
    (color i a+(if a=(word i/5^N+1)%5 then 1 else 0)))
def iterate(i:Nat):Nat→Nat | 0=>i | e+1=>next (iterate i e)
def check(i:Nat):Bool:=
  (word i<5^(N+1)) && (i+1>=count || word i<word (i+1)) &&
  (next i<count) && (prev i<count) && (fIndex i<count) &&
  (prev (next i)==i) && (next (prev i)==i) &&
  (word (fIndex i)==stepCode N (word i)) &&
  (rank i<OrbitRows{n}.total) && (OrbitRows{n}.rankSel (rank i)>=OrbitRows{n}.size) &&
  (rank (next i)==rank i) && (start i<count) &&
  (start i==ChunkedFinite.digit rootIndices 10 (rank i)) &&
  (rank (start i)==rank i) && (pos i<count) &&
  valid i && safe i && (iterate (start i) (pos i)==i)
def keyCheck(i:Nat):Bool:=
  let j:=ChunkedFinite.digit keyRepresentatives 10 i
  j<count && rawKey N 5 (word j)==OrbitWitness{n}.keyAt (OrbitRows{n}.size+i)
theorem probe:checkRange check 0 32=true:=by decide
#print axioms probe
end OrbitCore{n}
''')
 print(n,C,nc,len(reps),max(j for _,j in pos.values()))
if __name__=='__main__':gen(int(sys.argv[1]))
