import Mathlib
namespace OMA.S_de_bruijn_minimum_discrepancy
def occ {k : Nat} (w : Nat → Fin k) (a : Fin k) (s L : Nat) : Nat :=
  ((List.range L).filter fun i => w (s + i) = a).length
def IsDeBruijn (n k : Nat) (w : Nat → Fin k) : Prop :=
  (∀ i, w (i + k ^ n) = w i) ∧
    ∀ i j, i < k ^ n → j < k ^ n → (∀ t < n, w (i + t) = w (j + t)) → i = j
end OMA.S_de_bruijn_minimum_discrepancy
namespace OMA.R_de_bruijn_minimum_discrepancy_R1
def H2 : Prop := ∀ k : Nat, 5 ≤ k →
  ∃ w : Nat → Fin k, OMA.S_de_bruijn_minimum_discrepancy.IsDeBruijn 2 k w ∧
    ∀ s L (a b : Fin k), L ≤ k ^ 2 →
      OMA.S_de_bruijn_minimum_discrepancy.occ w a s L ≤
        OMA.S_de_bruijn_minimum_discrepancy.occ w b s L + 2
end OMA.R_de_bruijn_minimum_discrepancy_R1
