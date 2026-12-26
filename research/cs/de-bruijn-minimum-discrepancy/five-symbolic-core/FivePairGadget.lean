import Mathlib.Tactic
namespace FivePairGadget

/-- Width-n bounds for each singleton and cyclic adjacent pair. The
    complement bounds follow from total mass n+5. -/
def Safe (n : Nat) (h : Fin 5 → Nat) : Prop :=
  (∀ a, h a ≤ n) ∧ ∀ a, 2 ≤ h a + h (a+1) ∧ h a + h (a+1) ≤ n+2

/-- Before the switch of the weight-w orbit A_w, its augmented counts
    have the indicated form. -/
theorem low_before (n w r : Nat) (hw:1 ≤ w) (hr:r<n-w) :
    Safe n ![n-w-r, r+1, 1, w+1, 2] := by
  unfold Safe
  constructor
  · intro a; fin_cases a <;> simp <;> omega
  · intro a; fin_cases a <;> simp <;> omega

/-- After the switch on A_w the buffer rotates one place. -/
theorem low_after (n w r:Nat) (hw:1 ≤ w) (hwn:w<n)
    (hr:n-w ≤ r) (hrn:r<n) :
    Safe n ![2, n-w, 1, n-r+1, r-(n-w)+1] := by
  unfold Safe
  constructor
  · intro a; fin_cases a <;> simp <;> omega
  · intro a; fin_cases a <;> simp <;> omega

/-- The weight-(w+1) orbit's buffer before the switch. -/
theorem high_before (n w r:Nat) (hw:1≤w)
    (hwn:w+1<n) (hr:r≤n-(w+1)) :
    Safe n ![n-(w+1)-r+2, r+1, 1, w+2, 0] := by
  unfold Safe
  constructor
  · intro a; fin_cases a <;> simp <;> omega
  · intro a; fin_cases a <;> simp <;> omega

/-- The weight-(w+1) orbit after the common-tail switch. -/
theorem high_after (n w r:Nat) (hw:1≤w)
    (hwn:w+1<n) (hr:n-(w+1)<r) (hrn:r<n) :
    Safe n ![0, n-(w+1)+2, 1, n-r+1, r-(n-(w+1))+1] := by
  unfold Safe
  constructor
  · intro a; fin_cases a <;> simp <;> omega
  · intro a; fin_cases a <;> simp <;> omega

def lowerBuf : Fin 5 → Int := ![0,1,1,1,2]
def upperBuf : Fin 5 → Int := ![2,1,1,1,0]
def rot (v : Fin 5 → Int) (a : Fin 5) := v (a-1)
def tok (b a : Fin 5) : Int := if a=b then 1 else 0

/-- Exact buffer recurrence at the two swapped successors. -/
theorem pair_transfer :
    (∀ a, rot upperBuf a=lowerBuf a+tok 1 a-tok 4 a) ∧
    (∀ a, rot lowerBuf a=upperBuf a+tok 4 a-tok 1 a) := by
  constructor <;> intro a <;> fin_cases a <;> decide

/-- The pair phase encoding uses five translation phases and a tag
    alternating at the switch; the ten blocks give the CRT pair. -/
theorem pair_block_unique (i j : Fin 10)
    (h5 : i.val%5=j.val%5) (h2 : i.val%2=j.val%2) : i=j := by
  apply Fin.ext
  omega

theorem pair_block_exists (q : Fin 5) (tag : Fin 2) :
    ∃ j : Fin 10, j.val%5=q.val ∧ j.val%2=tag.val := by
  fin_cases q <;> fin_cases tag <;> decide
end FivePairGadget
#print axioms FivePairGadget.low_before
#print axioms FivePairGadget.low_after
#print axioms FivePairGadget.high_before
#print axioms FivePairGadget.high_after
#print axioms FivePairGadget.pair_transfer
#print axioms FivePairGadget.pair_block_unique
#print axioms FivePairGadget.pair_block_exists
