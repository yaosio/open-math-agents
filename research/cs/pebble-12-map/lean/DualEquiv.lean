import DualPullback

namespace PebbleDual
abbrev ZP := ℤ × ℤ

def zA (x : ZP) : ZP := (4*x.1-1,x.2-x.1)
def zB (x : ZP) : ZP := (x.1-x.2,4*x.2+1)
def zform (q : C) (x : ZP) : ℤ := q.c*x.1-q.a*x.2-q.e

def Bad (x : ZP) : Prop := (0<x.1 ∧ x.2<0) ∨ (x.1<0 ∧ 0<x.2)
def Safe (x : ZP) : Prop := Bad x ∨
  ∃ k u v : ℕ, run k=some (u,v) ∧ 0<u ∧ 0<v ∧ x=(↑u,↑v)

lemma badA (x : ZP) (h : Bad x) : Bad (zA x) := by
  rcases x with ⟨u,v⟩
  unfold Bad zA at *
  dsimp at *
  omega

lemma badB (x : ZP) (h : Bad x) : Bad (zB x) := by
  rcases x with ⟨u,v⟩
  unfold Bad zB at *
  dsimp at *
  omega

lemma zformA (q : C) (x : ZP) : zform (A q) x = zform q (zA x) := by
  simp [zform,zA,A]
  ring

lemma zformB (q : C) (x : ZP) : zform (B q) x = zform q (zB x) := by
  simp [zform,zB,B]
  ring

lemma safe_closed (hn : ∀ n, run n ≠ none) (x : ZP) (hx : Safe x) :
    Safe (zA x) ∧ Safe (zB x) := by
  rcases hx with bad|⟨k,u,v,hr,hu,hv,rfl⟩
  · exact ⟨Or.inl (badA _ bad),Or.inl (badB _ bad)⟩
  · by_cases h : u<v
    · constructor
      · right
        refine ⟨k+1,4*u-1,v-u,?_,by omega,by omega,?_⟩
        · simp [run,hr,step,h]
        · simp [zA,Nat.cast_sub (show 1≤4*u by omega),Nat.cast_sub (Nat.le_of_lt h)]
      · left; right
        simp [Bad,zB]
        push_cast
        omega
    · by_cases h' : v+1<u
      · constructor
        · left; left
          simp [Bad,zA]
          push_cast
          omega
        · right
          refine ⟨k+1,u-v,4*v+1,?_,by omega,by omega,?_⟩
          · simp [run,hr,step,h,h']
          · simp [zB,Nat.cast_sub (show v≤u by omega)]
      · exfalso
        exact hn (k+1) (by simp [run,hr,step,h,h'])

lemma safe_no_stop (hn : ∀ n, run n ≠ none) (x : ZP) (hx : Safe x) :
    x.1-x.2 ≠ 0 ∧ x.1-x.2 ≠ 1 := by
  rcases hx with bad|⟨k,u,v,hr,hu,hv,rfl⟩
  · unfold Bad at bad
    omega
  · constructor <;> intro he
    · have h : u=v := by omega
      exact hn (k+1) (by simp [run,hr,step,h])
    · have h : u=v+1 := by omega
      exact hn (k+1) (by simp [run,hr,step,h])

lemma reach_no_zero (hn : ∀ n, run n ≠ none) (q : C) (hq : Reach q) :
    ∀ x, Safe x → zform q x ≠ 0 := by
  induction hq with
  | base0 =>
      intro x hx
      have h := (safe_no_stop hn x hx).1
      simpa [zform] using h
  | base1 =>
      intro x hx he
      have h := (safe_no_stop hn x hx).2
      simp [zform] at he
      omega
  | a h ih =>
      intro x hx
      rw [zformA]
      exact ih _ (safe_closed hn x hx).1
  | b h ih =>
      intro x hx
      rw [zformB]
      exact ih _ (safe_closed hn x hx).2

/-- Converse to the backwards linear-semigroup reduction, with no
spurious solutions from removing the guards. -/
theorem no_dual_of_nonhalt (hn : ∀ n, run n ≠ none) :
    ∀ q, Reach q → 3*q.c-q.a ≠ q.e := by
  intro q hq he
  have hs : Safe (3,1) := Or.inr ⟨0,3,1,rfl,by decide,by decide,rfl⟩
  apply reach_no_zero hn q hq (3,1) hs
  simp [zform]
  omega

theorem dual_iff : (∀ n, run n ≠ none) ↔
    (∀ q, Reach q → 3*q.c-q.a ≠ q.e) :=
  ⟨no_dual_of_nonhalt,nonhalt_of_no_dual⟩

#print axioms dual_iff
end PebbleDual
