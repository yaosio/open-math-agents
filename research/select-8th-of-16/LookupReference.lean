import MaskReference
namespace SelectionProjection.Certificate

/-- A table lookup is abstracted so large kernel certificates can use
a bounded-depth index (cf. Cremer's upper-certificate checker, CC BY 4.0). -/
abbrev ClaimLookup := ℕ → Option PackedClaim
def LookupSound (lookup : ClaimLookup) : Prop :=
  ∀ i c, lookup i = some c → c.Sound

def maskRefCheckL {n : ℕ} (lookup : ClaimLookup) (P : Matrix n) (k b : ℕ)
    (ref : Reference n) : Bool :=
  match lookup ref.1 with
  | none => false
  | some c => decide (c.n = n ∧ c.k = k ∧ b ≤ c.b) &&
      maskRenameCheck P c.rows ref.2

theorem maskRefCheckL_sound {n : ℕ} (lookup : ClaimLookup) (P : Matrix n)
    (k b : ℕ) (ref : Reference n) (hp : LookupSound lookup)
    (h : maskRefCheckL lookup P k b ref = true) : Hard P k b := by
  unfold maskRefCheckL at h
  split at h
  · contradiction
  · rename_i c hc
    have hcs := hp ref.1 c hc
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hn,hk,hb⟩,hr⟩ := h
    have hq : Hard (decode n c.rows) k b := by
      have hq0 : Hard (decode c.n c.rows) c.k c.b := hcs
      cases c with
      | mk m j a rows =>
        dsimp at hn hk hb hr hq0 ⊢
        subst m
        subst j
        exact budget_weaken hb hq0
    exact fastRenameCheck_sound (maskRenameCheck_valid hr) hq
#print axioms maskRefCheckL_sound
end SelectionProjection.Certificate
