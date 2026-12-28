import WalshProjection

open scoped BigOperators
namespace APNSwitchParity

variable {P X : Type*} [Fintype P] [Fintype X]
abbrev V (n : ℕ) := Fin n → ZMod 2

def inc {n : ℕ} (I : P → X → ZMod 2) (base : P → Prop)
    [DecidablePred base] (s : P → V n) (c : V n) (x : X) : ZMod 2 :=
  ∑ p, if base p ∧ s p = c then I p x else 0

def mult {n : ℕ} (base : P → Prop) [DecidablePred base]
    (s : P → V n) (c : V n) : ZMod 2 :=
  ∑ p, if base p ∧ s p = c then 1 else 0

def hsum (I : P → X → ZMod 2) (h : X → ZMod 2) (p : P) : ZMod 2 :=
  ∑ x, h x * I p x

def switched {n : ℕ} (I : P → X → ZMod 2) (h : X → ZMod 2)
    (s : P → V n) (d : V n) (p : P) : V n :=
  if hsum I h p = 1 then s p+d else s p

lemma add_d_eq {n : ℕ} (v c d : V n) : v+d=c ↔ v=c+d := by
  constructor <;> intro h
  · have hh := congrArg (·+d) h
    simpa [add_assoc,APNWalshProjection.add_self_zero] using hh
  · rw [h,add_assoc,APNWalshProjection.add_self_zero,add_zero]

lemma split_inc {n : ℕ} (I : P → X → ZMod 2) (base : P → Prop)
    [DecidablePred base] (s : P → V n) (c : V n)
    (h : X → ZMod 2) :
    (∑ x, h x * inc I base s c x) =
    ∑ p, if base p ∧ s p=c then hsum I h p else 0 := by
  classical
  simp only [inc,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : base p ∧ s p=c <;> simp [hp,hsum]

/-- The exact linear incidence certificate for exclude-multiplicity parity
under a fixed output-direction switch. The plane array is arbitrary; in
the APN application it consists of all affine two-planes. -/
theorem parity_change {n : ℕ} (I : P → X → ZMod 2)
    (base : P → Prop) [DecidablePred base] (s : P → V n)
    (d c : V n) (h : X → ZMod 2) :
    mult base (switched I h s d) c + mult base s c =
    ∑ x, h x * (inc I base s c x + inc I base s (c+d) x) := by
  classical
  simp only [mul_add,Finset.sum_add_distrib]
  rw [split_inc,split_inc]
  unfold mult
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rcases APNWalshProjection.two_cases (hsum I h p) with hh|hh
  · simp [switched,hh]
    split_ifs <;> decide
  · by_cases hb : base p
    · simp only [switched,hh,if_true,hb,true_and]
      simp only [add_d_eq]
      exact add_comm _ _
    · simp [hb]

/-- The directional-incidence relation implies parity preservation whenever
the switch annihilates both the all-ones vector and all d-plane incidences. -/
theorem preserve {n : ℕ} (I : P → X → ZMod 2)
    (base : P → Prop) [DecidablePred base] (s : P → V n)
    (d c : V n) (h : X → ZMod 2)
    (hrel : ∀ x, inc I base s c x + inc I base s (c+d) x =
                 1 + inc I base s d x)
    (hJ : ∑ x, h x = 0)
    (hplane : ∀ p, s p=d → hsum I h p=0) :
    mult base (switched I h s d) c = mult base s c := by
  have hp := parity_change I base s d c h
  simp_rw [hrel,mul_add,mul_one,Finset.sum_add_distrib,hJ,zero_add,split_inc] at hp
  have hz : (∑ p, if base p ∧ s p=d then hsum I h p else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with h'
    · exact hplane p h'.2
    · rfl
  rw [hz] at hp
  have h2 := congrArg (· + mult base s c) hp
  have hz' : mult base s c + mult base s c = 0 := by
    rcases APNWalshProjection.two_cases (mult base s c) with h|h <;> rw [h] <;> decide
  simpa [add_assoc,hz'] using h2

/-- Two incidence vectors with even coordinate sums that agree off one
coordinate must also agree there. This removes any need to assume the
initial exclude multiplicities odd when deriving the incidence relation. -/
theorem equal_at_base {X : Type*} [Fintype X] (a : X)
    (u v : X → ZMod 2) (hu : ∑ x, u x = 0) (hv : ∑ x, v x = 0)
    (h : ∀ x, x≠a → u x=v x) : u=v := by
  classical
  have hh : (∑ x ∈ Finset.univ.erase a, u x) =
      ∑ x ∈ Finset.univ.erase a, v x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact h x (Finset.ne_of_mem_erase hx)
  have hu' := Finset.sum_erase_add (s:=Finset.univ) u (Finset.mem_univ a)
  have hv' := Finset.sum_erase_add (s:=Finset.univ) v (Finset.mem_univ a)
  rw [hu,hh] at hu'
  rw [hv] at hv'
  have ha : u a = v a := add_left_cancel (hu'.trans hv'.symm)
  funext x
  by_cases hx : x=a
  · simpa [hx] using ha
  · exact h x hx

#print axioms parity_change
#print axioms preserve
#print axioms equal_at_base
end APNSwitchParity
