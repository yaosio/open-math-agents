import LB.Tree
namespace LB
open Classical
variable {α:Type*} [Fintype α] [DecidableEq α]

/-- The actual comparison outcomes, *not* promises imposed on the
adversary's inputs, must establish a solved partial order at a leaf. -/
noncomputable def CTree.certifiedPath (i:ℕ) (f:α→ℕ) : CTree α→SPO α→Prop
  | .leaf e,P=>Solved P i e
  | .node x y l r,P=>
    if P.lt x y then l.certifiedPath i f P
    else if P.le y x then r.certifiedPath i f P
    else if f x<f y then l.certifiedPath i f (P.add x y)
    else r.certifiedPath i f (P.add y x)

theorem CTree.correct_certifiedPath (T:CTree α) (P:SPO α) (i:ℕ)
    (hT:Correct P i T) (f:α→ℕ) (hf:IsLinExt P f):
    T.certifiedPath i f P := by
  classical
  induction T generalizing P with
  | leaf e=>exact solved_of_correct_leaf hT
  | node x y l r ihl ihr=>
    unfold CTree.certifiedPath
    by_cases hxy:P.lt x y
    · rw [if_pos hxy]
      exact ihl P (correct_lt_of_lt hT hxy) hf
    rw [if_neg hxy]
    by_cases hyx:P.le y x
    · rw [if_pos hyx]
      exact ihr P (correct_ge_of_le hT hyx) hf
    rw [if_neg hyx]
    by_cases h:f x<f y
    · rw [if_pos h]
      exact ihl (P.add x y) (correct_add_left hT hyx) (isLinExt_add hf h)
    · rw [if_neg h]
      have hne:x≠y:=fun e=>hyx (Or.inl e.symm)
      have h' : f y<f x := lt_of_le_of_ne (Nat.le_of_not_gt h) (fun e=>hne (hf.1 e.symm))
      exact ihr (P.add y x) (correct_add_right hT (not_le_of_lt_input hf h')) (isLinExt_add hf h')

/-- Any restriction on the adversary's inputs may be imposed in a
lower-bound argument, while retaining the original certification
condition. The promise may depend arbitrarily on the complete input. -/
theorem CTree.restricted_adversary {P:SPO α} {i d:ℕ} (T:CTree α)
    (hT:Correct P i T) (hD:∀ f,IsLinExt P f→T.pathLen f≤d) (A:(α→ℕ)→Prop):
    ∀ f,IsLinExt P f→A f→T.certifiedPath i f P ∧ T.pathLen f≤d :=
  fun f hf _=>⟨T.correct_certifiedPath P i hT f hf,hD f hf⟩

#print axioms CTree.restricted_adversary
end LB
