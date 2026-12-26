"""Generate a Lean kernel certificate for any explicitly supplied de Bruijn word."""
import sys,json
from pathlib import Path
n,k=map(int,sys.argv[1:3]);w=json.load(open(sys.argv[3]));N=k**n
assert len(w)==N and len({tuple((w+w[:n-1])[i:i+n]) for i in range(N)})==N
rows=[];c=[0]*k
for a in w:rows.append(c.copy());c[a]+=1
assert c==[N//k]*k
lo=[[min(r[a]-r[b] for r in rows) for b in range(k)]for a in range(k)]
assert all(r[a]-r[b]<=lo[a][b]+n for r in rows for a in range(k) for b in range(k))
def arr(a):
 return '#['+','.join(arr(x) if isinstance(x,list) else str(x) for x in a)+']'
name=f'FiniteDB{n}x{k}'
s=f'''import FiniteBalance
import Mathlib.Data.List.FinRange

namespace {name}
open N2Block FiniteBalance
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def letters : Array (Fin {k}) := {arr(w)}
def prefixTable : Array (Array Int) := {arr(rows)}
def lowTable : Array (Array Int) := {arr(lo)}
def letter (i:Fin {N}) : Fin {k} := letters.getD i.val 0
def p (i:Fin {N}) (a:Fin {k}) : Int := (prefixTable.getD i.val #[]).getD a.val 0
def lo (a b:Fin {k}) : Int := (lowTable.getD a.val #[]).getD b.val 0
def word : Nat→Fin {k} := periodic {N} letter (by decide)

theorem step_one : ∀ i:Fin {N},∀ a:Fin {k},
    p (nextResidue (by decide) i) a-p i a=(if letter i=a then 1 else 0)-
      (if i.val={N-1} then {N//k} else 0) := by decide

theorem step : ∀ i:Fin {N},∀ a b:Fin {k},
    p (nextResidue (by decide) i) a-p (nextResidue (by decide) i) b-(p i a-p i b)=
      (if letter i=a then 1 else 0)-(if letter i=b then 1 else 0) := by
  intro i a b
  have h:=step_one i a
  have j:=step_one i b
  omega

theorem bounds : ∀ i:Fin {N},∀ a b:Fin {k},lo a b≤p i a-p i b ∧ p i a-p i b≤lo a b+{n} := by decide

def window (i:Fin {N}) : List (Fin {k}) := List.ofFn (fun t:Fin {n}=>word (i.val+t.val))

theorem windows : (List.ofFn window).Nodup := by decide

theorem result : IsDeBruijn {n} {k} word ∧
    ∀ s L (a b:Fin {k}),L≤{k}^{n} → occ word a s L≤occ word b s L+{n} := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    unfold word periodic
    congr 1
    apply Fin.ext
    exact Nat.add_mod_right i {N}
  · intro i j hi hj H
    have HI:Function.Injective window := List.nodup_ofFn.mp windows
    have E:window ⟨i,hi⟩=window ⟨j,hj⟩ := by
      unfold window
      congr 1
      funext t
      exact H t.val t.isLt
    exact congrArg Fin.val (HI E)
  · intro s L a b _
    exact bound_of_finite (n:={n}) (by decide) letter p lo step bounds s L a b
end {name}
#print axioms {name}.result
'''
Path(name+'.lean').write_text(s)
