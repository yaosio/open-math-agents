import Lean

/-!
A reusable exact finite transition certificate: a saturated nonnegative
capacity bound forces every contributing transition to be tight. Specialize
to sorted Boolean compare-exchange gates and arbitrary wire cuts.
-/
namespace TransportTight
def bit (b : Bool) : Int := if b then 1 else 0
def cap (si sj : Bool) : Int := if si && !sj then 1 else 0
def delta (si sj xi xj : Bool) : Int :=
  bit (si && xi) + bit (sj && xj) -
    bit (si && (xi && xj)) - bit (sj && (xi || xj))

theorem delta_le (si sj xi xj : Bool) : delta si sj xi xj ≤ cap si sj := by
  cases si <;> cases sj <;> cases xi <;> cases xj <;> decide

theorem outgoing_tight (xi xj : Bool)
    (h : delta true false xi xj = cap true false) :
    xi = true ∧ xj = false := by
  cases xi <;> cases xj <;> simp [delta, cap, bit] at h ⊢

theorem incoming_tight (xi xj : Bool)
    (h : delta false true xi xj = cap false true) :
    ¬ (xi = true ∧ xj = false) := by
  cases xi <;> cases xj <;> simp [delta, cap, bit] at h ⊢

theorem sum_le (steps : List (Int × Int))
    (h : ∀ p ∈ steps, p.1 ≤ p.2) :
    (steps.map Prod.fst).sum ≤ (steps.map Prod.snd).sum := by
  induction steps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have hs : ∀ q ∈ ps, q.1 ≤ q.2 := by
      intro q hq
      exact h q (by simp [hq])
    have ht := ih hs
    simp only [List.map_cons, List.sum_cons]
    omega

theorem all_tight (steps : List (Int × Int))
    (h : ∀ p ∈ steps, p.1 ≤ p.2)
    (heq : (steps.map Prod.fst).sum = (steps.map Prod.snd).sum) :
    ∀ p ∈ steps, p.1 = p.2 := by
  induction steps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have hs : ∀ q ∈ ps, q.1 ≤ q.2 := by
      intro q hq
      exact h q (by simp [hq])
    have ht := sum_le ps hs
    simp only [List.map_cons, List.sum_cons] at heq
    have hp' : p.1 = p.2 := by omega
    have ht' : (ps.map Prod.fst).sum = (ps.map Prod.snd).sum := by omega
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hp'
    · exact ih hs ht' q hq

end TransportTight
#print axioms TransportTight.all_tight
#print axioms TransportTight.delta_le
#print axioms TransportTight.outgoing_tight
#print axioms TransportTight.incoming_tight
