import Mathlib.Tactic
namespace GlobalCertificate

/-- A finite certificate row gives a number and the largest excluded cost. -/
structure Claim where
  m : ℕ
  k : ℕ

/-- The same global table can certify both generated mixed-radix slots and
external sparse claims. No acyclicity check is needed: every recursive use
is checked to be on a strictly smaller number. -/
def Below (Reachable : ℕ → ℕ → Prop) (N : ℕ) (atSlot : ℕ → Claim) (M : ℕ) : Prop :=
  ∀ i<N, (atSlot i).m<M → ¬ Reachable (atSlot i).m (atSlot i).k

theorem all_of_local {Reachable : ℕ → ℕ → Prop} {N : ℕ} {atSlot : ℕ → Claim}
    (localProof : ∀ i<N, Below Reachable N atSlot (atSlot i).m →
      ¬ Reachable (atSlot i).m (atSlot i).k) :
    ∀ i<N, ¬ Reachable (atSlot i).m (atSlot i).k := by
  suffices h : ∀ m, ∀ i<N, (atSlot i).m=m → ¬ Reachable (atSlot i).m (atSlot i).k by
    intro i hi
    exact h _ i hi rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hi he
    apply localProof i hi
    intro j hj hlt
    exact ih _ (by omega) j hj rfl

/-- A lower bound remains valid when decreasing the forbidden budget. -/
lemma use_bound {Reachable : ℕ → ℕ → Prop}
    (mono : ∀ {m a b}, Reachable m a → a≤b → Reachable m b)
    {N : ℕ} {atSlot : ℕ → Claim} {M m k : ℕ}
    (ih : Below Reachable N atSlot M) (hm : m<M)
    (witness : ∃ i<N, (atSlot i).m=m ∧ k≤(atSlot i).k) :
    ¬ Reachable m k := by
  obtain ⟨i,hi,he,hk⟩ := witness
  intro hr
  exact ih i hi (by omega) (he ▸ mono hr hk)

/-- It suffices to establish the local splitting inequalities. A verifier can
provide them by any sound exact method (explicit splits, packed masks, etc.). -/
theorem local_of_splits {Reachable : ℕ → ℕ → Prop}
    (split : ∀ {m k}, 2≤m → Reachable m k →
       ∃ x y a b, x<m ∧ y<m ∧ 0<x ∧ 0<y ∧ a+b=k ∧
         Reachable x a ∧ Reachable y b ∧ (x+y=m ∨ (1<x ∧ 1<y ∧ x*y=m)))
    {m k : ℕ} (hm : 2≤m)
    (lower : ℕ → ℕ)
    (valid : ∀ v<m, ∀ c, Reachable v c → lower v<c)
    (sum : ∀ x y, 0<x → 0<y → x+y=m → k≤lower x+lower y+1)
    (mul : ∀ x y, 1<x → 1<y → x*y=m → k≤lower x+lower y+1) :
    ¬ Reachable m k := by
  intro hr
  obtain ⟨x,y,a,b,hx,hy,hxp,hyp,hab,hrx,hry,h⟩ := split hm hr
  have h₁ := valid x hx a hrx
  have h₂ := valid y hy b hry
  rcases h with h|⟨hxp',hyp',h⟩
  · have := sum x y hxp hyp h; omega
  · have := mul x y hxp' hyp' h; omega

#print axioms all_of_local
#print axioms use_bound
#print axioms local_of_splits
end GlobalCertificate
