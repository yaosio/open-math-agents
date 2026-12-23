import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
namespace ClippedCredit
open ArithmeticFunction
abbrev sig := sigma 1
abbrev v (p n : ℕ) := n.factorization p

def profile (d m p : ℕ) : ℕ := min (v p d) (v p (sig m))
theorem clip_add (K a b : ℕ) : min K (min K a+b)=min K (a+b) := by
  omega

theorem sig_pos {m : ℕ} (hm : 0<m) : 0<sig m := by
  have hmem : m∈m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩
  rw [ArithmeticFunction.sigma_one_apply]
  exact lt_of_lt_of_le hm (Finset.single_le_sum (fun d _=>Nat.zero_le d) hmem)

theorem profile_prime_adjoin {q m : ℕ} (hq : q.Prime) (hm : 0<m) (hqm : q.Coprime m)
    (d p : ℕ) :
    profile d (m*q) p=min (v p d) (profile d m p+v p (q+1)) := by
  have hSig : sig (m*q)=sig m*(q+1) := by
    have hqS : sig q=q+1 := by
      simpa [Finset.sum_range_succ,Nat.add_comm] using (ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hq)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hqm.symm,hqS]
  unfold profile v
  rw [hSig,Nat.factorization_mul (sig_pos hm).ne' (Nat.succ_ne_zero q),Finsupp.add_apply,clip_add]

/-- Equal clipped profiles stay equal on adjoining a common fresh row,
as does any prescribed numerator congruence. -/
theorem state_preserves {q m n d M : ℕ} (hq : q.Prime) (hm : 0<m) (hn : 0<n)
    (hqm : q.Coprime m) (hqn : q.Coprime n)
    (hProf : ∀ p,profile d m p=profile d n p) (hMod : sig m ≡ sig n [MOD M]) :
    (∀ p,profile d (m*q) p=profile d (n*q) p) ∧ sig (m*q) ≡ sig (n*q) [MOD M] := by
  constructor
  · intro p
    rw [profile_prime_adjoin hq hm hqm,profile_prime_adjoin hq hn hqn,hProf p]
  · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hqm.symm,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hqn.symm]
    exact hMod.mul (Nat.ModEq.refl (sig q))


theorem profile_exact {d m g : ℕ} (hd : 0<d) (hm : 0<m) (hg : 0<g) :
    d.gcd (sig m)=g ↔ ∀ p,profile d m p=v p g := by
  have hG (p : ℕ) : v p (d.gcd (sig m))=profile d m p := by
    unfold profile v
    rw [Nat.factorization_gcd hd.ne' (sig_pos hm).ne']
    rfl
  constructor
  · intro he p
    rw [←hG,he]
  · intro he
    apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ hd).ne' hg.ne'
    intro p
    exact (hG p).trans (he p)
#print axioms profile_exact
#print axioms profile_prime_adjoin
#print axioms state_preserves
end ClippedCredit
