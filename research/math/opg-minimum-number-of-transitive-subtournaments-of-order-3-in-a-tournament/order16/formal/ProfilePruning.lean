import Mathlib.Tactic

namespace PackingProfiles

/-- When every triangle uses a private edge, a packing saturating the private
edge budget cannot contain a triangle using three private edges. -/
theorem private_saturation (x y e : ℕ)
    (hsize : x + y = e) (hcost : 3*x + y ≤ e) :
    x = 0 ∧ y = e := by omega

/-- If only one private edge can remain unused, a private-only triple is
impossible as well. -/
theorem private_near_saturation (x y e : ℕ)
    (hsize : e ≤ x+y+1) (hcost : 3*x+y ≤ e) :
    x = 0 := by omega

variable {α β γ : Type*}
variable (valid : α → β → γ → Prop)

/-- A pointwise lower bound on the third profile can rule out all choices
at once. This is valid for arbitrary finite or infinite allocation domains. -/
theorem prune_third (p : α → ℕ) (q : β → ℕ)
    (r lo : γ → ℕ) (t : ℕ) (hle : ∀ c, lo c ≤ r c)
    (h : ∃ a b c, valid a b c ∧ t ≤ p a+q b+lo c) :
    ∃ a b c, valid a b c ∧ t ≤ p a+q b+r c := by
  obtain ⟨a,b,c,hv,ht⟩ := h
  exact ⟨a,b,c,hv,by have := hle c; omega⟩

/-- Upper profile rectangles certify uniform failure, not only a sample. -/
theorem prune_rectangle (p pl : α → ℕ) (q ql : β → ℕ)
    (r rl : γ → ℕ) (t : ℕ)
    (hp : ∀ a, p a ≤ pl a) (hq : ∀ b, q b ≤ ql b)
    (hr : ∀ c, r c ≤ rl c)
    (h : ∀ a b c, valid a b c → pl a+ql b+rl c < t) :
    ∀ a b c, valid a b c → p a+q b+r c < t := by
  intro a b c hv
  have h₁ := hp a
  have h₂ := hq b
  have h₃ := hr c
  have h₄ := h a b c hv
  omega

/-- Max-plus elimination of the first two resource allocations. The attained
maximum hypothesis is automatic for a nonempty finite set of allocations. -/
theorem maxplus_failure_iff (p : α → ℕ) (q : β → ℕ)
    (r h : γ → ℕ) (t : ℕ)
    (upper : ∀ a b c, valid a b c → p a+q b ≤ h c)
    (attained : ∀ c, ∃ a b, valid a b c ∧ p a+q b = h c) :
    (∀ a b c, valid a b c → p a+q b+r c < t) ↔
      ∀ c, h c+r c < t := by
  constructor
  · intro hf c
    obtain ⟨a,b,hv,he⟩ := attained c
    simpa [he] using hf a b c hv
  · intro hf a b c hv
    have h₁ := upper a b c hv
    have h₂ := hf c
    omega

end PackingProfiles
#print axioms PackingProfiles.private_saturation
#print axioms PackingProfiles.private_near_saturation
#print axioms PackingProfiles.prune_third
#print axioms PackingProfiles.prune_rectangle
#print axioms PackingProfiles.maxplus_failure_iff
