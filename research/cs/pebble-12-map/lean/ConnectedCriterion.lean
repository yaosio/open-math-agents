import DualPullback

namespace PebbleDual
abbrev State := ℕ × ℕ

def weight (x : State) : ℕ := x.1+x.2

def iter : ℕ → State → Option State
  | 0, x => some x
  | n+1,x => (iter n x).bind step

lemma iter_start (n : ℕ) : iter n (3,1) = run n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter,run,ih]

lemma iter_prepend (n : ℕ) (x : State) :
    iter (n+1) x = (step x).bind (iter n) := by
  induction n generalizing x with
  | zero => cases h : step x <;> simp [iter,h]
  | succ n ih =>
      rw [iter,ih]
      cases h : step x <;> simp [h,iter]

lemma step_weight (x y : State) (h : step x=some y) : weight x≤weight y := by
  obtain ⟨u,v⟩ := x
  unfold step at h
  dsimp at h
  split at h
  · injection h with he
    rw [← he]
    unfold weight
    dsimp
    omega
  · split at h
    · injection h with he
      rw [← he]
      unfold weight
      dsimp
      omega
    · contradiction

lemma iter_weight (n : ℕ) (x y : State) (h : iter n x=some y) :
    weight x≤weight y := by
  induction n generalizing x y with
  | zero =>
      have he : x=y := by simpa [iter] using h
      rw [he]
  | succ n ih =>
      rw [iter_prepend] at h
      cases hs : step x with
      | none => simp [hs] at h
      | some z =>
          have hz : iter n z=some y := by simpa [hs] using h
          exact (step_weight x z hs).trans (ih z y hz)

def Anc (x t : State) : Prop := ∃ n, iter n x=some t

lemma anc_backward (x y t : State) (h : step x=some y) (hy : Anc y t) :
    Anc x t := by
  obtain ⟨n,hn⟩ := hy
  exact ⟨n+1,by simp [iter_prepend,h,hn]⟩

lemma anc_forward (x y t : State) (ht : step t=none) (h : step x=some y)
    (hx : Anc x t) : Anc y t := by
  obtain ⟨n,hn⟩ := hx
  cases n with
  | zero =>
      have he : x=t := by simpa [iter] using hn
      rw [he,ht] at h
      contradiction
  | succ n =>
      rw [iter_prepend,h] at hn
      exact ⟨n,by simpa using hn⟩

inductive Conn (x : State) : State → Prop
  | refl : Conn x x
  | fwd {y z} : Conn x y → step y=some z → Conn x z
  | bwd {y z} : Conn x y → step z=some y → Conn x z

lemma conn_anc (x y t : State) (h : Conn x y) (ht : step t=none)
    (hx : Anc x t) : Anc y t := by
  induction h with
  | refl => exact hx
  | fwd h hs ih => exact anc_forward _ _ _ ht hs ih
  | bwd h hs ih => exact anc_backward _ _ _ hs ih

lemma terminal_of_none (n : ℕ) (x : State) (h : iter n x=none) :
    ∃ t, Anc x t ∧ step t=none := by
  induction n with
  | zero => simp [iter] at h
  | succ n ih =>
      cases hi : iter n x with
      | none => exact ih hi
      | some t =>
          have ht : step t=none := by simpa [iter,hi] using h
          exact ⟨t,⟨n,hi⟩,ht⟩

/-- It suffices to construct unboundedly large states in the undirected
valid-transition component, not necessarily simulate the forward run. -/
theorem nonhalt_of_unbounded_component
    (h : ∀ N : ℕ, ∃ y : State, Conn (3,1) y ∧ N<weight y) :
    ∀ n : ℕ, run n ≠ none := by
  intro n hn
  have hi : iter n (3,1)=none := (iter_start n).trans hn
  obtain ⟨t,ht,hs⟩ := terminal_of_none n (3,1) hi
  obtain ⟨y,hy,hw⟩ := h (weight t)
  obtain ⟨k,hk⟩ := conn_anc (3,1) y t hy hs ht
  have hh := iter_weight k y t hk
  omega

/-- The exact composition A followed backwards by B, with a positive
two-parameter family of valid edges. -/
theorem bridge {x : State} {p q : ℕ} (hp : 0<p) (hq : 0<q)
    (h : Conn x (p,p+4*q+1)) : Conn x (4*p+q-1,q) := by
  have ha : step (p,p+4*q+1)=some (4*p-1,4*q+1) := by
    have hlt : p<p+4*q+1 := by omega
    simp [step,hlt]
    omega
  have hb : step (4*p+q-1,q)=some (4*p-1,4*q+1) := by
    have hlt : ¬4*p+q-1<q := by omega
    have hgt : q+1<4*p+q-1 := by omega
    simp [step,hlt,hgt]
    omega
  exact Conn.bwd (Conn.fwd h ha) hb

#print axioms nonhalt_of_unbounded_component
#print axioms bridge
end PebbleDual
