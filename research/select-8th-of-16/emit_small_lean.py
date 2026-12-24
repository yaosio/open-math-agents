import json,sys
from projection_bound import below
d=json.load(open(sys.argv[1]));n,k=d['n'],d['k'];nodes=d['nodes'];o=['import PackedLedger','import WordMasks','namespace SelectionProjection.Certificate','set_option maxRecDepth 100000','set_option maxHeartbeats 100000000']
def arr(xs):return '#['+', '.join(map(str,xs))+']'
def finfun(xs):return f'(fun x => ({arr(xs)}[x.val]! : ℕ))'
def perm(xs):return f'(fun x => ⟨{arr(xs)}[x.val]! % {n}, Nat.mod_lt _ (by decide)⟩)'
for i,(p,b,r) in enumerate(nodes):
 o.append(f'def c{i} : PackedClaim := ⟨{n},{k-1},{b},{arr(p)}⟩')
 tag=r[0]
 if tag=='branch':
  data=r[1]
  # generate a match for each ordered incomparable pair, default for redundant
  o.append(f'def choice{i} (a b : Fin {n}) : Bool × Reference {n} :=\n  match a.val, b.val with')
  for key,(side,j,f) in data.items():
   a,c=map(int,key.split(','));ss='true' if side else 'false';rr='false' if side else 'true'
   o.append(f'  | {a}, {c} => ({ss}, {j}, {perm(f)})')
   o.append(f'  | {c}, {a} => ({rr}, {j}, {perm(f)})')
  o.append('  | _, _ => (true, 0, fun x => x)')
 o.append(f'theorem p{i} : c{i}.Sound := by')
 if tag=='key':
  _,mask,e=r;o.append(f'  apply fastKeyCheck_sound (mask:={mask}) (e:=(⟨{e},by decide⟩ : Fin {n}))\n  decide')
 elif tag=='phi':
  _,lo,hi=r;o.append(f'  apply wordPhiCheck_sound (pred:={finfun(below(tuple(p)))}) (succ:={finfun(p)}) (lower:={lo}) (upper:={hi})\n  decide')
 elif tag=='zero':o.append('  apply zero_hard\n  decide')
 else:
  o.append(f'  apply branchRefCheck_sound (prior := {arr([f"c{j}"for j in range(i)])}) (choice := choice{i})')
  o.append('  · intro q hq')
  o.append(f'    have hh : '+ ' ∨ '.join(f'q = c{j}' for j in range(i))+' := by simpa using hq')
  o.append('    rcases hh with '+ '|'.join('rfl' for _ in range(i)))
  for j in range(i):o.append(f'    · exact p{j}')
  o.append('  · decide')
o.append(f'#print axioms p{d["root"]}\nend SelectionProjection.Certificate')
open(f'SmallFormal{n}_{k}.lean','w').write('\n\n'.join(o)+'\n')
