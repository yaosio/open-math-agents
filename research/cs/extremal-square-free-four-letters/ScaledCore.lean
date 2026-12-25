import Lean
namespace SadieScaledCore

def SF (w : List (Fin 4)) : Prop :=
  ∀ i l : Nat, 1 ≤ l → i+2*l ≤ w.length →
    ¬ ∀ j, i ≤ j → j < i+l → w[j]? = w[j+l]?

def Witness (w : List (Fin 4)) (p : Nat × Fin 4) (l : Nat) : Prop :=
  ∃ i, 1 ≤ l ∧ i+2*l ≤ w.length+1 ∧ ∀ t, t<l →
    (w.take p.1 ++ p.2 :: w.drop p.1)[i+t]? =
    (w.take p.1 ++ p.2 :: w.drop p.1)[i+l+t]?

def Ext (w : List (Fin 4)) : Prop :=
  ∃ p : Nat × Fin 4, p.1 ≤ w.length ∧ ∀ l, ¬ Witness w p l

def Scaled (w : List (Fin 4)) : Prop :=
  ∀ B, 1 ≤ B → 5*B-1 ≤ w.length →
    ∃ p q : Nat × Fin 4, p ≠ q ∧ p.1 ≤ B ∧ q.1 ≤ B ∧
      (∀ l, l ≤ 2*B → ¬ Witness w p l) ∧
      (∀ l, l ≤ 2*B → ¬ Witness w q l)

/-- Interface to the two-insertion case of the already accepted left_end theorem.
    This is a hypothesis here, not an extra axiom. -/
def DoublingTwo (w : List (Fin 4)) : Prop :=
  ∀ B (p q : Nat × Fin 4), p ≠ q → p.1 ≤ B → q.1 ≤ B →
    p.1 ≤ w.length → q.1 ≤ w.length →
    ∀ lp lq, 2*B+1 ≤ lp → 2*B+1 ≤ lq →
    Witness w p lp → Witness w q lq →
    4*(B+1)+2*B ≤ w.length+1

theorem scaled_reduction (w : List (Fin 4)) (hn : 4 ≤ w.length)
    (hD : DoublingTwo w) (hS : Scaled w) : Ext w := by
  classical
  apply Classical.byContradiction
  intro he
  let B := (w.length+1)/5
  have hb : 1 ≤ B := by dsimp [B]; omega
  have hB : 5*B-1 ≤ w.length := by dsimp [B]; omega
  have hN : w.length+1 ≤ 5*B+4 := by dsimp [B]; omega
  obtain ⟨p,q,hpq,hp,hq,hsp,hsq⟩ := hS B hb hB
  have getW (r : Nat × Fin 4) (hr : r.1 ≤ B) : ∃ l, Witness w r l := by
    apply Classical.byContradiction
    intro hnw
    exact he ⟨r,by omega,fun l hl => hnw ⟨l,hl⟩⟩
  obtain ⟨lp,hlp⟩ := getW p hp
  obtain ⟨lq,hlq⟩ := getW q hq
  have hpl : 2*B+1 ≤ lp := by apply Classical.byContradiction; intro hh; exact hsp lp (by omega) hlp
  have hql : 2*B+1 ≤ lq := by apply Classical.byContradiction; intro hh; exact hsq lq (by omega) hlq
  have h := hD B p q hpq hp hq (by omega) (by omega) lp lq hpl hql hlp hlq
  omega
end SadieScaledCore
#print axioms SadieScaledCore.scaled_reduction
