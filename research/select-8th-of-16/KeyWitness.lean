import StaticBoundBridge
namespace SelectionProjection.Certificate
open Finset

def maskSet (n : ℕ) (m : ℕ) : Finset (Fin n) :=
  univ.filter fun i => m.testBit i.val

def keyWitnessCheck {n : ℕ} (P : Matrix n) (k b mask : ℕ) (e : Fin n) : Bool :=
  let L := maskSet n mask
  decide ((∀ i, P i i = false) ∧
    (∀ i j l, P i j = true → P j l = true → P i l = true) ∧
    k < n ∧ L.card = k ∧
    (∀ u v, P u v = true → v ∈ L → u ∈ L) ∧
    e ∈ minB P Lᶜ ∧
    b < (maxB P (insert e L)).card - 1 + ((minB P Lᶜ).card - 1))

theorem keyWitnessCheck_sound {n : ℕ} {P : Matrix n} {k b mask : ℕ}
    {e : Fin n} (h : keyWitnessCheck P k b mask e = true) :
    Hard P k b := by
  obtain ⟨hi,ht,hk,hcard,hdown,hmin,hbound⟩ := of_decide_eq_true h
  apply static_hard P hi ht hk
  right
  let L := maskSet n mask
  have hL : L ∈ downB P k := by
    simp [downB, L, hcard]
    exact hdown
  have hC : (L,e) ∈ cb P k := by simp [cb,hL,hmin,L]
  have hkey : (maxB P (insert e L)).card - 1 + ((minB P Lᶜ).card - 1) ≤ keyB P k := by
    unfold keyB
    exact Finset.le_sup (f := fun s : Finset (Fin n) × Fin n =>
      (maxB P (insert s.2 s.1)).card - 1 + ((minB P s.1ᶜ).card - 1)) hC
  rw [←keyB_eq P hi ht]
  exact hbound.trans_le hkey

#print axioms keyWitnessCheck_sound
end SelectionProjection.Certificate
