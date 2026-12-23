import UniformNeutralShift
namespace UniformOddLayerCount
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
-- Reuse historical OddLayerCount numerical layer parametrization.
/-- All distinct odd prime-power divisors, counted once each. -/
def layers (B : ℕ) : Finset ℕ :=
  (B.primeFactors.erase 2).biUnion (fun p=>(range (v p B)).image (fun i=>p^(i+1)))

/-- Number of prime factors of the odd part, counted with multiplicity. -/
def oddOmega (B : ℕ) : ℕ := ∑ p∈B.primeFactors.erase 2,v p B

theorem layers_card (B : ℕ) : (layers B).card=oddOmega B := by
  classical
  unfold layers oddOmega
  rw [Finset.card_biUnion]
  · apply sum_congr rfl
    intro p hp
    have hPr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
    rw [card_image_of_injOn (by
      intro i hi j hj he
      have hh := Nat.pow_right_injective hPr.two_le he
      omega),card_range]
  · intro p hp q hq hne
    apply disjoint_left.mpr
    intro r hr hr'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    obtain ⟨j,hj,hEq⟩ := mem_image.mp hr'
    have hP := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
    have hQ := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)
    have hd : p∣p^(i+1) := dvd_pow_self _ (by omega)
    rw [←hEq] at hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hP hQ).mp (hP.dvd_of_dvd_pow hd))

theorem layers_spec {B : ℕ} (hB : 0<B) (hEven : Even B) (t : ℕ) (ht : t∈layers B) :
    ∃ ell i : ℕ,ell.Prime ∧ Odd ell ∧ t=ell^(i+1) ∧ 2*t∣B := by
  unfold layers at ht
  obtain ⟨p,hp,htp⟩ := mem_biUnion.mp ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp htp
  have hPr := Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have hOdd := hPr.odd_of_ne_two (ne_of_mem_erase hp)
  have hdiv : p^(i+1)∣B :=
    (hPr.pow_dvd_iff_le_factorization hB.ne').mpr (Nat.succ_le_of_lt (mem_range.mp hi))
  have h2p := ((Nat.coprime_primes Nat.prime_two hPr).mpr (ne_of_mem_erase hp).symm).pow_right (i+1)
  exact ⟨p,i,hPr,hOdd,rfl,h2p.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hEven) hdiv⟩

/-- For each odd pair with q=3 mod 4, this numerical threshold
depends only on the smaller prime; both the source shift and
threshold are explicit. -/
theorem uniform_omega {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p) (hq4:q%4=3):
    ∃T:ℕ,(T=p-1∨T=(p-1)*p) ∧ ∀a b:ℕ,0<a→0<b→
      Even (b+v q (G 2 T)+1)→T*p≤oddOmega (b+v q (G 2 T)+1)→
      ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨T,hT,hRule⟩:=UniformNeutralShift.all_odd_source_layers hp hq hpq hp3 hq4
  refine ⟨T,hT,?_⟩
  intro a b ha hb hEven hCount
  exact hRule a b ha hb (layers (b+v q (G 2 T)+1)) (by rwa [layers_card])
    (layers_spec (by omega) hEven)
#print axioms uniform_omega
end UniformOddLayerCount
