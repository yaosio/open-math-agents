import Lean

/-! The directed complete bipartite graph can be partitioned into alternating
cycles via a Latin square and a chosen cyclic permutation of the A vertices.
The algebraic claims are type-generic. -/
namespace Alternating

variable {A B C : Type}
variable (L : A → B → C) (F : C → A → B) (I : C → B → A)
variable (next prev : A → A)
variable (hrow : ∀ c a, L a (F c a) = c)
variable (hcol : ∀ a b, F (L a b) a = b)
variable (hleft : ∀ c a, I c (F c a) = a)
variable (hright : ∀ c b, F c (I c b) = b)
variable (hnext : ∀ a, prev (next a) = a)
variable (hprev : ∀ a, next (prev a) = a)

def forward (c : C) : Sum A B → Sum A B
  | .inl a => .inr (F c a)
  | .inr b => .inl (next (I c b))

include hleft in
theorem forward_twice (c : C) (a : A) :
    forward F I next c (forward F I next c (.inl a)) = .inl (next a) := by
  simp [forward,hleft]

include L hrow hcol in
theorem uniqueAB (a : A) (b : B) :
    ∃ c, forward F I next c (.inl a) = .inr b ∧
      ∀ c', forward F I next c' (.inl a) = .inr b → c' = c := by
  refine ⟨L a b,?_,?_⟩
  · simp [forward,hcol]
  · intro c h
    have eq : F c a = b := by simpa [forward] using h
    rw [← eq,hrow]

include L prev hrow hcol hleft hright hnext hprev in
theorem uniqueBA (a : A) (b : B) :
    ∃ c, forward F I next c (.inr b) = .inl a ∧
      ∀ c', forward F I next c' (.inr b) = .inl a → c'=c := by
  refine ⟨L (prev a) b,?_,?_⟩
  · have h := hleft (L (prev a) b) (prev a)
    rw [hcol] at h
    simp [forward,h,hprev]
  · intro c h
    have he : next (I c b) = a := by simpa [forward] using h
    have E : I c b = prev a := by rw [← he,hnext]
    have hf := hright c b
    rw [E] at hf
    rw [← hf,hrow]

-- If t selects a transversal, then the special arc A_a -> B_(t a)
-- belongs to the color L(a,t(a)), and each color has exactly one such arc.
include hrow hcol in
theorem transversal_cut (t : A → B)
    (ht : Function.Injective (fun a => L a (t a)))
    (hs : Function.Surjective (fun a => L a (t a))) (c : C) :
    ∃ a, forward F I next c (.inl a) = .inr (t a) ∧
      ∀ b, forward F I next c (.inl b) = .inr (t b) → b=a := by
  obtain ⟨a,ha⟩ := hs c
  refine ⟨a,?_,?_⟩
  · rw [← ha]
    simp [forward,hcol]
  · intro b hb
    apply ht
    have eq : F c b = t b := by simpa [forward] using hb
    change L b (t b) = L a (t a)
    rw [← eq,hrow]
    exact ha.symm

-- The deleted arc's successor in its alternating cycle is B_(t a)->A_(next a).
include hleft hcol in
theorem after_cut_arc (t : A → B) (a : A) :
    forward F I next (L a (t a)) (.inr (t a)) = .inl (next a) := by
  have h := hleft (L a (t a)) a
  rw [hcol] at h
  simp [forward,h]

-- Iterate every other edge in a color cycle: the A-index follows next.
def iter {T : Type} (f : T → T) (a : T) : Nat → T
  | 0 => a
  | n+1 => f (iter f a n)

include hleft in
theorem alternate_iter (c : C) (a : A) (n : Nat) :
    iter (forward F I next c) (.inl a) (2*n) = .inl (iter next a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    simp only [iter]
    rw [ih,forward_twice F I next hleft]

end Alternating

#print axioms Alternating.uniqueAB
#print axioms Alternating.uniqueBA
#print axioms Alternating.transversal_cut
#print axioms Alternating.after_cut_arc
#print axioms Alternating.alternate_iter
