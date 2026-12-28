import Mathlib.Tactic
open scoped BigOperators
namespace PebbleDual

def step (x : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let (u,v) := x
  if u<v then some (4*u-1,v-u)
  else if v+1<u then some (u-v,4*v+1)
  else none

def run : ℕ → Option (ℕ × ℕ)
  | 0 => some (3,1)
  | n+1 => (run n).bind step

structure C where
  a : ℤ
  c : ℤ
  e : ℤ

def A (q : C) : C := ⟨q.a, q.a+4*q.c, q.e+q.c⟩
def B (q : C) : C := ⟨4*q.a+q.c, q.c, q.e+q.a⟩

inductive Reach : C → Prop
  | base0 : Reach ⟨1,1,0⟩
  | base1 : Reach ⟨1,1,1⟩
  | a {q} : Reach q → Reach (A q)
  | b {q} : Reach q → Reach (B q)

def form (q : C) (x : ℕ × ℕ) : ℤ := q.c * (x.1 : ℤ) - q.a * (x.2 : ℤ) - q.e

def Good (x : ℕ × ℕ) : Prop := ∀ q, Reach q → form q x ≠ 0

theorem form_A (q : C) (u v : ℕ) (hu : 0<u) (h : u<v) :
    form q (4*u-1,v-u) = form (A q) (u,v) := by
  have hu' : 1 ≤ 4*u := by omega
  unfold form A
  dsimp
  push_cast [Nat.cast_sub hu',Nat.cast_sub (Nat.le_of_lt h)]
  ring

theorem form_B (q : C) (u v : ℕ) (h : v+1<u) :
    form q (u-v,4*v+1) = form (B q) (u,v) := by
  have h' : v ≤ u := by omega
  unfold form B
  dsimp
  push_cast [Nat.cast_sub h']
  ring

theorem step_good (u v : ℕ) (hu : 0<u) (hv : 0<v) (hg : Good (u,v)) :
    ∃ y : ℕ × ℕ, step (u,v) = some y ∧ 0<y.1 ∧ 0<y.2 ∧ Good y := by
  by_cases h : u<v
  · refine ⟨(4*u-1,v-u), by simp [step,h], by omega, by omega, ?_⟩
    intro q hq
    rw [form_A q u v hu h]
    exact hg _ (Reach.a hq)
  · by_cases h' : v+1<u
    · refine ⟨(u-v,4*v+1), by simp [step,h,h'], by omega, by omega, ?_⟩
      intro q hq
      rw [form_B q u v h']
      exact hg _ (Reach.b hq)
    · have he : u=v ∨ u=v+1 := by omega
      rcases he with he|he
      · exfalso
        apply hg ⟨1,1,0⟩ Reach.base0
        simp [form,he]
      · exfalso
        apply hg ⟨1,1,1⟩ Reach.base1
        simp [form,he]

/-- It is enough to rule out a single linear relation in the positive
coefficient semigroup, with no forward run guards to model. -/
theorem nonhalt_of_no_dual (h : ∀ q, Reach q → 3*q.c-q.a ≠ q.e) :
    ∀ n : ℕ, run n ≠ none := by
  have hg : Good (3,1) := by
    intro q hq he
    apply h q hq
    simp [form] at he
    omega
  have hrun : ∀ n : ℕ, ∃ y : ℕ × ℕ, run n = some y ∧ 0<y.1 ∧ 0<y.2 ∧ Good y := by
    intro n
    induction n with
    | zero => exact ⟨(3,1),rfl,by decide,by decide,hg⟩
    | succ n ih =>
        obtain ⟨⟨u,v⟩,hr,hu,hv,hg'⟩ := ih
        obtain ⟨y,hy,h1,h2,hg''⟩ := step_good u v hu hv hg'
        exact ⟨y,by simp [run,hr,hy],h1,h2,hg''⟩
  intro n hn
  obtain ⟨y,hy,_,_,_⟩ := hrun n
  rw [hn] at hy
  contradiction

theorem coeff_invariants (q : C) (h : Reach q) :
    1≤q.a ∧ 1≤q.c ∧ 0≤q.e ∧ q.a%4=1 ∧ q.c%4=1 ∧
    3*q.e ≤ q.a+q.c+1 := by
  induction h with
  | base0 => decide
  | base1 => decide
  | a h ih =>
      rcases ih with ⟨ha,hc,he,ham,hcm,hb⟩
      simp only [A]
      omega
  | b h ih =>
      rcases ih with ⟨ha,hc,he,ham,hcm,hb⟩
      simp only [B]
      omega

/-- Any hypothetical stop relation lies in a narrow coefficient cone. -/
theorem narrow_cone (q : C) (h : Reach q) (he : 3*q.c-q.a=q.e) :
    2*q.c+3 ≤ q.a ∧ q.a ≤ 3*q.c := by
  obtain ⟨ha,hc,he0,ham,hcm,hb⟩ := coeff_invariants q h
  omega

#print axioms nonhalt_of_no_dual
#print axioms narrow_cone
end PebbleDual
