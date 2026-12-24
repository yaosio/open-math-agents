import CertificateBranch
import LB.Key
namespace SelectionProjection.Certificate
open Finset

def spo {n : ℕ} (P : Matrix n)
    (hi : ∀ i, P i i = false)
    (ht : ∀ i j l, P i j = true → P j l = true → P i l = true) :
    LB.SPO (Fin n) where
  lt := rel P
  irrefl i h := by have hh := hi i; simp [rel, hh] at h
  trans := ht _ _ _

def toLB {n : ℕ} : SelectionProjection.Tree n → LB.CTree (Fin n)
  | .leaf e => .leaf e
  | .cmp i j a b => .node i j (toLB a) (toLB b)

theorem toLB_eval {n : ℕ} (t : SelectionProjection.Tree n) (v : Fin n → ℕ) :
    (toLB t).eval v = t.run v := by
  induction t with
  | leaf e => rfl
  | cmp i j a b ha hb =>
    by_cases h : v i < v j <;> simp [toLB, LB.CTree.eval, SelectionProjection.Tree.run, h, ha, hb]

theorem toLB_path {n : ℕ} (t : SelectionProjection.Tree n) (v : Fin n → ℕ) :
    (toLB t).pathLen v = (t.trace v).length := by
  induction t with
  | leaf e => rfl
  | cmp i j a b ha hb =>
    by_cases h : v i < v j <;>
      simp [toLB, LB.CTree.pathLen, SelectionProjection.Tree.trace, h, ha, hb, Nat.add_comm]

/-- Reuse the published, Lean-proved two-sided lower bound with an exact
bridge to our selection tree semantics. Rank in LB is one-based. -/
theorem static_hard {n : ℕ} (P : Matrix n)
    (hi : ∀ i, P i i = false)
    (ht : ∀ i j l, P i j = true → P j l = true → P i l = true)
    {k b : ℕ} (hk : k < n)
    (h : (2 : ℤ)^b < LB.Phi (spo P hi ht) (k+1) ∨
      b < LB.KEY (spo P hi ht) (k+1)) :
    Hard P k b := by
  rintro ⟨t, hs⟩
  let Q := spo P hi ht
  have hc : LB.Correct Q (k+1) (toLB t) := by
    intro v hv
    rw [toLB_eval]
    simpa using (hs v hv.1 hv.2).1
  have hd : ∀ v, LB.IsLinExt Q v → (toLB t).pathLen v ≤ b := by
    intro v hv
    rw [toLB_path]
    exact (hs v hv.1 hv.2).2
  rcases h with h | h
  · have hle := LB.Phi_le_two_pow_of_cost Q (i:=k+1) (by omega)
      (by simpa using Nat.succ_le_of_lt hk) (toLB t) hc b hd
    exact (not_lt_of_ge hle) h
  · exact (not_lt_of_ge (LB.KEY_le_of_cost hc b hd)) h

/-- Executable finite versions of the published definitions. -/
def downB {n : ℕ} (P : Matrix n) (j : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun S => S.card = j ∧ ∀ u v, P u v = true → v ∈ S → u ∈ S

def minB {n : ℕ} (P : Matrix n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun v => ∀ u ∈ S, P u v = false

def maxB {n : ℕ} (P : Matrix n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun v => ∀ u ∈ S, P v u = false

def cb {n : ℕ} (P : Matrix n) (k : ℕ) : Finset (Finset (Fin n) × Fin n) :=
  univ.filter fun s => s.1 ∈ downB P k ∧ s.2 ∈ minB P s.1ᶜ

def phiB {n : ℕ} (P : Matrix n) (k : ℕ) : ℤ :=
  ((∑ L ∈ downB P k, 2^((minB P Lᶜ).card-1) : ℕ) : ℤ) +
  ((∑ A ∈ downB P (k+1), 2^((maxB P A).card-1) : ℕ) : ℤ) -
  ((cb P k).card : ℤ)

def keyB {n : ℕ} (P : Matrix n) (k : ℕ) : ℕ :=
  (cb P k).sup fun s => (maxB P (insert s.2 s.1)).card - 1 +
    ((minB P s.1ᶜ).card - 1)

theorem downB_eq {n : ℕ} (P : Matrix n) (hi ht) (j : ℕ) :
    downB P j = LB.Down (spo P hi ht) j := by
  classical
  ext S
  rw [LB.mem_Down]
  simp only [downB, mem_filter, mem_univ, true_and, LB.IsDownSet, spo, rel]
  exact and_comm

theorem minB_eq {n : ℕ} (P : Matrix n) (hi ht) (S : Finset (Fin n)) :
    minB P S = LB.minimals (spo P hi ht) S := by
  classical
  ext v
  rw [LB.mem_minimals]
  simp [minB, spo, rel]

theorem maxB_eq {n : ℕ} (P : Matrix n) (hi ht) (S : Finset (Fin n)) :
    maxB P S = LB.maximals (spo P hi ht) S := by
  classical
  ext v
  rw [LB.mem_maximals]
  simp [maxB, spo, rel]

theorem cb_eq {n : ℕ} (P : Matrix n) (hi ht) (k : ℕ) :
    cb P k = LB.C (spo P hi ht) (k+1) := by
  classical
  ext s
  rw [LB.mem_C]
  simp only [cb, mem_filter, mem_univ, true_and, Nat.add_sub_cancel]
  rw [downB_eq P hi ht, minB_eq P hi ht]

theorem phiB_eq {n : ℕ} (P : Matrix n) (hi ht) (k : ℕ) :
    phiB P k = LB.Phi (spo P hi ht) (k+1) := by
  classical
  unfold phiB LB.Phi LB.FG LB.FGdual LB.bOf LB.aOf
  simp only [Nat.add_sub_cancel]
  simp only [downB_eq P hi ht, minB_eq P hi ht, maxB_eq P hi ht, cb_eq P hi ht]

theorem keyB_eq {n : ℕ} (P : Matrix n) (hi ht) (k : ℕ) :
    keyB P k = LB.KEY (spo P hi ht) (k+1) := by
  classical
  unfold keyB LB.KEY LB.aOf LB.bOf
  simp only [minB_eq P hi ht, maxB_eq P hi ht, cb_eq P hi ht]

def staticCheck {n : ℕ} (P : Matrix n) (k b : ℕ) : Bool :=
  decide ((∀ i, P i i = false) ∧
    (∀ i j l, P i j = true → P j l = true → P i l = true) ∧
    k < n ∧ ((2 : ℤ)^b < phiB P k ∨ b < keyB P k))

theorem staticCheck_sound {n : ℕ} {P : Matrix n} {k b : ℕ}
    (h : staticCheck P k b = true) : Hard P k b := by
  obtain ⟨hi,ht,hk,hb⟩ := of_decide_eq_true h
  apply static_hard P hi ht hk
  simpa only [←phiB_eq P hi ht, ←keyB_eq P hi ht] using hb

#print axioms staticCheck_sound
end SelectionProjection.Certificate
