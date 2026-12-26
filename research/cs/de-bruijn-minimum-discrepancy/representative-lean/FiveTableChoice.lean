import FiveOrbitCertificate
import FiveRawKey
import ChunkedRange
import Mathlib.Tactic
namespace FiveTableChoice
open Equiv Equiv.Perm FiveRegister FiveCanonical FiveFastKey FiveWordCode FiveRawKey FiveOrbitCertificate
open ChunkedRange
set_option maxHeartbeats 0

/-- The finite certificate can supply indices as witnesses rather
than verifying a hash table at all. Lookup is a classical choice from
the certified unique keys; this function is never executed in a proof. -/
noncomputable def tableOf (n size:Nat) (row:Nat→Row) (ranks:Nat→Nat):Table n:=by
  classical
  exact ⟨size,row,fun k=>if h:∃j<size,(row j).key=k then Classical.choose h else size,ranks⟩

theorem sorted_inj {size:Nat} {row:Nat→Row}
    (h:∀j,j+1<size→(row j).key<(row (j+1)).key):
    ∀ i j,i<size→j<size→(row i).key=(row j).key→i=j:=by
  have hm:∀ j<size,∀ i<j,(row i).key<(row j).key:=by
    intro j hj
    induction j with
    | zero=>intro i hi;omega
    | succ j ih=>
      intro i hi
      by_cases E:i=j
      · subst i;exact h j hj
      · exact lt_trans (ih (by omega) i (by omega)) (h j hj)
  intro i j hi hj E
  by_contra hn
  rcases lt_or_gt_of_ne hn with H|H
  · exact (ne_of_lt (hm j hj i H)) E
  · exact (ne_of_lt (hm i hi j H)) E.symm

theorem raw_correct {n size:Nat} {row:Nat→Row} {ranks:Nat→Nat}
    (hs:∀ j,j+1<size→(row j).key<(row (j+1)).key)
    (j:Nat) (hj:j<size):
    (tableOf n size row ranks).rawFind (row j).key=j:=by
  classical
  unfold tableOf
  dsimp
  split
  · rename_i H
    have E:=Classical.choose_spec H
    exact sorted_inj hs _ _ E.1 hj E.2
  · rename_i H
    exact False.elim (H ⟨j,hj,rfl⟩)

theorem inverse_of_sorted {n size:Nat} {row:Nat→Row} {ranks:Nat→Nat}
    (hs:∀ j,j+1<size→(row j).key<(row (j+1)).key)
    (hk:∀j<size,(row j).key=fastKey (rep n (row j))):
    ∀j<size,find (tableOf n size row ranks) (rep n (row j))=some j:=by
  intro j hj
  unfold find
  dsimp only
  rw [←hk j hj,raw_correct hs j hj]
  simp [tableOf,hj]

/-- A provided ordinary row index proves inclusion from a single key
equality, without evaluating any lookup or unfolding its orbit. -/
theorem witnessOrd {n:Nat} (hn:0<n) (A:Core n) (D:Table n)
    (hk:∀j<D.size,(D.row j).key=fastKey (rep n (D.row j)))
    (hi:∀j<D.size,find D (rep n (D.row j))=some j)
    {x:State n} {j:Nat} (hj:j<D.size) (h:(D.row j).key=fastKey x):
    find D x=some j := by
  exact (find_orbit hn D hk hi j hj x).2 ((fastKey_iff hn).1 ((hk j hj).symm.trans h))

theorem witnessCore {n:Nat} (hn:0<n) (A:Core n)
    (stable:∀ x,F n x∈C A↔x∈C A)
    {s x:State n} (hs:s∈C A) (h:fastKey s=fastKey x):x∈C A:=
  (GenericAssembly.same_mem stable ((fastKey_iff hn).1 h)).1 hs

/-- A Boolean range can certify every independent arithmetic row. -/
theorem all_range {f:Nat→Bool} {L:Nat} (h:checkRange f 0 L=true):
    ∀ i<L,f i=true:=by
  intro i hi
  simpa using checkRange_sound f 0 L h ⟨i,hi⟩
end FiveTableChoice
#print axioms FiveTableChoice.inverse_of_sorted
#print axioms FiveTableChoice.witnessOrd
