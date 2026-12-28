import Mathlib.Tactic

/-! Exact local mirror of the three Reachable constructors and self/pow lemmas from
    FormalConjectures.Mathoverflow.«75792». This is a limitation of fixed-modulus
    upper envelopes, not a counterexample to the integer-complexity conjecture. -/
namespace Mathoverflow75792
inductive Reachable : ℕ → ℕ → Prop
  | one : Reachable 1 1
  | add {m n a b} : Reachable m a → Reachable n b → Reachable (m + n) (a + b)
  | mul {m n a b} : Reachable m a → Reachable n b → Reachable (m * n) (a + b)

theorem Reachable.self (n : ℕ) (hn : 0 < n) : Reachable n n :=
  Nat.le_induction .one (fun _ _ ih ↦ .add ih .one) n hn

theorem Reachable.pow (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Reachable (m ^ n) (m * n) := by
  induction hn with
  | refl => convert Reachable.self m hm <;> simp
  | step hn ih => exact .mul ih (.self m hm)

-- For every fixed modulus and arbitrarily large exponent, every residue has
-- a reachable number larger than the target, attained with fewer than 2*n ones.
theorem fixed_modulus_insufficient (M B : ℕ) (hM : 0 < M) :
    ∃ n > B, ∀ r < M, ∃ x k : ℕ, 2^n < x ∧ k < 2*n ∧ x % M = r ∧ Reachable x k := by
  let T := M + B + 1
  have hT : 0 < T := by dsimp [T]; omega
  have hMT : M ≤ T := by dsimp [T]; omega
  refine ⟨96*T, by dsimp [T]; omega, ?_⟩
  intro r hr
  let s := if r=0 then M else r
  have hs : 0<s := by dsimp [s]; split <;> omega
  have hsM : s≤M := by dsimp [s]; split <;> omega
  have hres : s%M=r := by
    dsimp [s]
    split
    · simp_all
    · exact Nat.mod_eq_of_lt hr
  refine ⟨M*3^(62*T)+s,M+3*(62*T)+s,?_ ,by omega,?_,?_⟩
  · have h : (2:ℕ)^96 < 3^62 := by decide
    have hp := Nat.pow_lt_pow_left h (by omega : T≠0)
    rw [←pow_mul,←pow_mul] at hp
    have hl : 3^(62*T)≤M*3^(62*T) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (3^(62*T)) (show 1≤M by omega)
    omega
  · rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    exact hres
  · exact ((Reachable.self M hM).mul (Reachable.pow 3 (62*T) (by decide) (by omega))).add (Reachable.self s hs)

#print axioms fixed_modulus_insufficient
end Mathoverflow75792
