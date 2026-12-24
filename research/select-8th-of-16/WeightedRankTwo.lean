import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace WeightedRankTwo

/-- A finite bank of possible champions, their one-predecessor child
counts, and fixed nonnegative champion costs. -/
structure Bank (α : Type) where
  roots : Finset α
  children : α → ℕ
  surcharge : α → ℕ

def term {α : Type} (B : Bank α) (r : α) : ℕ :=
  2^(B.children r + B.surcharge r)

def pot {α : Type} (B : Bank α) : ℕ :=
  ∑ r ∈ B.roots, term B r

def measure {α : Type} (B : Bank α) : ℕ :=
  2^B.roots.card * pot B

/-- Root duel: the larger weighted root wins, erases the other,
and gains one child. -/
def duel {α : Type} [DecidableEq α] (B : Bank α) (w l : α) : Bank α :=
  { roots := B.roots.erase l
    children := Function.update B.children w (B.children w+1)
    surcharge := B.surcharge }

theorem duel_term_winner {α : Type} [DecidableEq α] (B:Bank α) (w l:α):
    term (duel B w l) w = 2 * term B w := by
  simp only [term,duel,Function.update_self]
  rw [show B.children w+1+B.surcharge w=(B.children w+B.surcharge w)+1 by omega,pow_succ]
  ac_rfl

theorem duel_term_other {α : Type} [DecidableEq α] (B:Bank α) (w l r:α)
    (h:r≠w):term (duel B w l) r = term B r := by
  simp [term,duel,Function.update_of_ne h]

theorem duel_pot {α : Type} [DecidableEq α] (B:Bank α) (w l:α)
    (hw:w∈B.roots) (hl:l∈B.roots) (hwl:w≠l)
    (hle:term B l≤term B w):pot B≤pot (duel B w l):=by
  classical
  let R:=(B.roots.erase l).erase w
  have hw':w∈B.roots.erase l:=Finset.mem_erase.mpr ⟨hwl,hw⟩
  have h1:=Finset.sum_erase_add B.roots (term B) hl
  have h2:=Finset.sum_erase_add (B.roots.erase l) (term B) hw'
  have h3:=Finset.sum_erase_add (B.roots.erase l) (term (duel B w l)) hw'
  have heq:∑ r ∈ R,term (duel B w l) r = ∑ r ∈ R,term B r:=by
    apply Finset.sum_congr rfl
    intro r hr
    exact duel_term_other B w l r (Finset.mem_erase.mp hr).1
  change (∑ r∈R,term B r)+term B w=∑ r∈B.roots.erase l,term B r at h2
  change (∑ r∈R,term (duel B w l) r)+term (duel B w l) w=
    ∑ r∈B.roots.erase l,term (duel B w l) r at h3
  rw [heq,duel_term_winner] at h3
  unfold pot
  change (∑ r ∈ B.roots, term B r) ≤ ∑ r ∈ B.roots.erase l, term (duel B w l) r
  omega

theorem duel_measure {α : Type} [DecidableEq α] (B:Bank α) (w l:α)
    (hw:w∈B.roots) (hl:l∈B.roots) (hwl:w≠l)
    (hle:term B l≤term B w):measure B≤2*measure (duel B w l):=by
  have hp:=duel_pot B w l hw hl hwl hle
  have hc:(duel B w l).roots.card+1=B.roots.card:=by
    simp [duel,Finset.card_erase_add_one hl]
  unfold measure
  rw [←hc,pow_succ]
  calc
    2^(duel B w l).roots.card*2*pot B ≤
        2^(duel B w l).roots.card*2*pot (duel B w l) := Nat.mul_le_mul_left _ hp
    _=2*(2^(duel B w l).roots.card*pot (duel B w l)):=by ac_rfl

/-- A non-root comparison can remove at most one possible child
from one root. -/
def loseChild {α : Type} [DecidableEq α] (B:Bank α) (r:α):Bank α :=
  {roots:=B.roots,children:=Function.update B.children r (B.children r-1),
   surcharge:=B.surcharge}

theorem loseChild_term {α : Type} [DecidableEq α] (B:Bank α) (r x:α):
    term B x≤2*term (loseChild B r) x:=by
  by_cases h:x=r
  · subst x
    cases hD:B.children r with
    | zero => simp [term,loseChild,hD]; omega
    | succ d =>
      simp only [term,loseChild,Function.update_self,hD,Nat.succ_sub_one]
      rw [show d+1+B.surcharge r=(d+B.surcharge r)+1 by omega,pow_succ]
      omega
  · simp [term,loseChild,Function.update_of_ne h]; omega

theorem loseChild_measure {α : Type} [DecidableEq α] (B:Bank α) (r:α):
    measure B≤2*measure (loseChild B r):=by
  unfold measure pot
  change 2^B.roots.card*(∑ x∈B.roots,term B x) ≤
    2*(2^B.roots.card*(∑ x∈B.roots,term (loseChild B r) x))
  have hp:(∑ x∈B.roots,term B x)≤∑ x∈B.roots,2*term (loseChild B r) x:=
    Finset.sum_le_sum (fun x _=>loseChild_term B r x)
  rw [←Finset.mul_sum] at hp
  calc
    _≤2^B.roots.card*(2*∑ x∈B.roots,term (loseChild B r) x):=Nat.mul_le_mul_left _ hp
    _=_:=by ac_rfl

/-- Abstract adversarial path: at each step the measure decreases by
at most a factor two. At the terminal state one root has one child. -/
inductive AdversarialPath {α : Type} : Bank α → Bank α → ℕ → Prop
  | done (B) : AdversarialPath B B 0
  | step {A B C : Bank α} {n : ℕ} (h:measure A≤2*measure B)
      (p:AdversarialPath B C n) : AdversarialPath A C (n+1)

theorem AdversarialPath.measure_bound {α : Type} {A C:Bank α} {n:ℕ}
    (p:AdversarialPath A C n):measure A≤2^n*measure C:=by
  induction p with
  | done B => simp
  | @step A B C n h p ih =>
    calc
      measure A≤2*measure B:=h
      _≤2*(2^n*measure C):=Nat.mul_le_mul_left _ ih
      _=2^(n+1)*measure C:=by rw [pow_succ];ac_rfl

theorem terminal_weight {α : Type} [DecidableEq α] (B:Bank α) (r:α)
    (hR:B.roots={r}) (hc:B.children r=1):
    measure B=2^(B.surcharge r+2):=by
  simp only [measure,pot,term,hR,hc,Finset.card_singleton,Finset.sum_singleton,pow_one]
  rw [show B.surcharge r+2=(1+B.surcharge r)+1 by omega,pow_succ]
  ac_rfl

theorem weighted_path_bound {α : Type} [DecidableEq α]
    {A C:Bank α} {n:ℕ} (p:AdversarialPath A C n) (r:α)
    (hR:C.roots={r}) (hc:C.children r=1):
    measure A≤2^(n+C.surcharge r+2):=by
  have h:=p.measure_bound
  rw [terminal_weight C r hR hc,←pow_add] at h
  simpa [Nat.add_assoc] using h

#print axioms duel_measure
#print axioms loseChild_measure
#print axioms weighted_path_bound
end WeightedRankTwo
