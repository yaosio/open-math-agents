import RevisitStructural
import PairGateContraction
namespace OddClosedPairImpossible
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformOddTowerSize
set_option maxHeartbeats 10000000

theorem geom_ge_len {p k:ℕ} (hp:0<p):k≤G p k:=by
  induction k with
  | zero=>simp [G]
  | succ k ih=>rw [Gsucc];have hh:0<p^k:=pow_pos hp _;omega

theorem geom_gt_len {p k:ℕ} (hp:2≤p) (hk:1<k):k<G p k:=by
  obtain ⟨j,rfl⟩:=(Nat.exists_eq_add_of_le (by omega:2≤k))
  induction j with
  | zero=>norm_num [G,Finset.sum_range_succ];omega
  | succ j ih=>
    have hh:0<p^(2+j):=pow_pos (by omega) _
    rw [show 2+(j+1)=2+j+1 by omega,Gsucc]
    have hI:=ih (by omega)
    omega

/-- For odd r dividing base−1, a nontrivial geometric sum cannot
be a pure r-power: LTE gives its r-valuation as v_r(length). -/
theorem one_mod_no_pure {r s L A:ℕ} (hr:r.Prime) (hr2:r≠2) (hs:1<s)
    (hL:1<L) (hMod:r∣s-1) (hPure:G s L=r^A):False:=by
  have hNo:¬r∣s:=by
    intro h
    have hh:=Nat.dvd_sub h hMod
    have he:s-(s-1)=1:=by omega
    rw [he] at hh
    exact hr.not_dvd_one hh
  have hLTE:=lte_pow_sub_one hr (hr.odd_of_ne_two hr2) hs hMod hNo (by omega:L≠0)
  rw [←G_sub_one s L hs.le] at hLTE
  change v r ((s-1)*G s L)=v r (s-1)+v r L at hLTE
  rw [v_mul (by omega:0<s-1) (Gpos _ _ (by omega))] at hLTE
  have hv:v r (G s L)=v r L:=by omega
  rw [hPure,v_qpow hr] at hv
  simp at hv
  have hD:r^(v r L)∣L:=(hr.pow_dvd_iff_le_factorization (by omega:L≠0)).mpr le_rfl
  have hLe:r^A≤L:=by rw [hv];exact Nat.le_of_dvd (by omega) hD
  have hGt:=geom_gt_len (by omega:2≤s) hL
  rw [hPure] at hGt
  omega

/-- If a geometric row is a pure odd prime power, its length
equals the first return gate, not a higher multiple. -/
theorem pure_min_gate {r s d L A:ℕ} (hr:r.Prime) (hr2:r≠2) (hs:1<s)
    (hd:0<d) (hL:0<L) (hA:0<A)
    (hGate:∀l,r∣G s l↔d∣l) (hPure:G s L=r^A):L=d:=by
  have hD:d∣L:=(hGate L).mp (by rw [hPure];exact dvd_pow_self r hA.ne')
  obtain ⟨k,hk⟩:=hD
  have hk0:0<k:=by by_contra! h;rw [show k=0 by omega,mul_zero] at hk;omega
  by_cases hk1:k=1
  · simpa [hk1] using hk
  have hCarry:=carry_active hr hr2 hs hd hL ((hGate d).mpr (dvd_refl _)) ⟨k,hk⟩
  rw [hPure,v_qpow hr,hk,Nat.mul_div_cancel_left k hd] at hCarry
  simp at hCarry
  have hD0:r^(v r (G s d))∣G s d:=(hr.pow_dvd_iff_le_factorization (Gpos _ _ hd).ne').mpr le_rfl
  have hD1:r^(v r k)∣k:=(hr.pow_dvd_iff_le_factorization hk0.ne').mpr le_rfl
  have hB:r^A≤G s d*k:=by
    rw [hCarry,pow_add]
    exact Nat.mul_le_mul (Nat.le_of_dvd (Gpos _ _ hd) hD0) (Nat.le_of_dvd hk0 hD1)
  have hT:G s L=G s d*G (s^d) k:=by rw [hk,G_times]
  have hp:2≤s^d:=by have hh:=Nat.pow_lt_pow_left hs hd.ne';simp at hh;omega
  have hGt:=geom_gt_len hp (by omega:1<k)
  have hBig:G s d*k<G s L:=by rw [hT];exact Nat.mul_lt_mul_of_pos_left hGt (Gpos _ _ hd)
  rw [hPure] at hBig
  omega

/-- Two distinct odd primes cannot have nontrivial geometric rows
which are pure powers of one another. -/
theorem no_mutual_pure {p q L M A B:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (hp2:p≠2) (hq2:q≠2) (hL:1<L) (hM:1<M) (hA:0<A) (hB:0<B)
    (hP:G p L=q^A) (hQ:G q M=p^B):False:=by
  have hpNo:¬p∣q-1:=fun h=>one_mod_no_pure hp hp2 hq.one_lt hM h hQ
  have hqNo:¬q∣p-1:=Nat.not_dvd_of_pos_of_lt (by have hh:=hp.two_le;omega) (by omega)
  obtain ⟨d,hd,hD⟩:=OneCarrierWindow.exact_gate hq hp (ne_of_gt hpq)
  obtain ⟨e,he,hE⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  have hLd:L=e:=pure_min_gate hq hq2 hp.one_lt (by omega) (by omega) hA hE hP
  have hMd:M=d:=pure_min_gate hp hp2 hq.one_lt (by omega) (by omega) hB hD hQ
  have hDivP:p∣q^A-1:=by
    have hG:G p L=p*G p (L-1)+1:=by
      rw [←RankTwoSaturation.Gsucc_left]
      congr 1
      omega
    rw [←hP,hG,Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  have hDivG:p∣G q A:=by
    rw [←G_sub_one q A hq.one_lt.le] at hDivP
    exact (hp.dvd_mul.mp hDivP).resolve_left hpNo
  have hDA:d∣A:=(hD A).mp hDivG
  have hDivQ:q∣p^B-1:=by
    have hG:G q M=q*G q (M-1)+1:=by
      rw [←RankTwoSaturation.Gsucc_left]
      congr 1
      omega
    rw [←hQ,hG,Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  have hDivG':q∣G p B:=by
    rw [←G_sub_one p B hp.one_lt.le] at hDivQ
    exact (hq.dvd_mul.mp hDivQ).resolve_left hqNo
  have hEB:e∣B:=(hE B).mp hDivG'
  rw [hLd] at hP
  rw [hMd] at hQ
  have hC:v p (G q d)=B:=by rw [hQ,v_qpow hp];simp
  have hF:v q (G p e)=A:=by rw [hP,v_qpow hq];simp
  have hStrict:=PairGateContraction.gate_product_strict hp hq (by omega:0<d) (by omega:0<e)
    (by rw [hC];exact hB) (by rw [hF];exact hA)
  rw [hC,hF,mul_comm B A] at hStrict
  exact (not_lt_of_ge (Nat.mul_le_mul (Nat.le_of_dvd hA hDA) (Nat.le_of_dvd hB hEB))) hStrict

/-- If a positive nontrivial integer has no prime divisor except q,
it is an actual positive q-power. -/
theorem pure_on_single {X q:ℕ} (hX:1<X) (hq:q.Prime)
    (hS:∀r∈X.primeFactors,r=q):
    0<v q X∧X=q^(v q X):=by
  classical
  have hN:X.primeFactors.Nonempty:=by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    rcases Nat.primeFactors_eq_empty.mp h with h0|h1 <;> omega
  obtain ⟨r,hr⟩:=hN
  have he:r=q:=hS r hr
  subst r
  have hSet:X.primeFactors={q}:=by
    apply Finset.ext
    intro r
    constructor
    · intro hr';exact Finset.mem_singleton.mpr (hS r hr')
    · intro hr';have h:=Finset.mem_singleton.mp hr';simpa [h] using hr
  have hV:0<v q X:=hq.factorization_pos_of_dvd (by omega) (Nat.mem_primeFactors.mp hr).2.1
  have hProd:=Nat.prod_factorization_pow_eq_self (by omega:X≠0)
  rw [Finsupp.prod,Nat.support_factorization,hSet,Finset.prod_singleton] at hProd
  exact ⟨hV,hProd.symm⟩

/-- A closed two-prime support has both geometric rows pure powers
of the other prime. -/
theorem closed_pair_pure {p q a b:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (ha:0<a) (hb:0<b)
    (hS:(sig (p^a*q^b)).primeFactors⊆(p^a*q^b).primeFactors):
    ∃ A B:ℕ,0<A∧0<B∧G p (a+1)=q^A∧G q (b+1)=p^B:=by
  have hM:0<p^a*q^b:=Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hSig:sig (p^a*q^b)=G p (a+1)*G q (b+1):=by
    rw [sigmul (((Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)).pow_left _ |>.pow_right _),gpow hp,gpow hq]
  have h1:∀r∈(G p (a+1)).primeFactors,r=q:=by
    intro r hr
    obtain ⟨hPr,hd,_⟩:=Nat.mem_primeFactors.mp hr
    have hSigD:r∣sig (p^a*q^b):=by rw [hSig];exact dvd_mul_of_dvd_left hd _
    have hMem:r∈(sig (p^a*q^b)).primeFactors:=Nat.mem_primeFactors.mpr ⟨hPr,hSigD,(sig_pos hM).ne'⟩
    have hD:r∣p^a*q^b:=(Nat.mem_primeFactors.mp (hS hMem)).2.1
    rcases hPr.dvd_mul.mp hD with h|h
    · have he:r=p:=(Nat.prime_dvd_prime_iff_eq hPr hp).mp (hPr.dvd_of_dvd_pow h)
      subst r
      exact False.elim ((own_not_dvd hp.one_lt (by omega)) hd)
    · exact (Nat.prime_dvd_prime_iff_eq hPr hq).mp (hPr.dvd_of_dvd_pow h)
  have h2:∀r∈(G q (b+1)).primeFactors,r=p:=by
    intro r hr
    obtain ⟨hPr,hd,_⟩:=Nat.mem_primeFactors.mp hr
    have hSigD:r∣sig (p^a*q^b):=by rw [hSig];exact dvd_mul_of_dvd_right hd _
    have hMem:r∈(sig (p^a*q^b)).primeFactors:=Nat.mem_primeFactors.mpr ⟨hPr,hSigD,(sig_pos hM).ne'⟩
    have hD:r∣p^a*q^b:=(Nat.mem_primeFactors.mp (hS hMem)).2.1
    rcases hPr.dvd_mul.mp hD with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hPr hp).mp (hPr.dvd_of_dvd_pow h)
    · have he:r=q:=(Nat.prime_dvd_prime_iff_eq hPr hq).mp (hPr.dvd_of_dvd_pow h)
      subst r
      exact False.elim ((own_not_dvd hq.one_lt (by omega)) hd)
  have hX:1<G p (a+1):=lt_trans (by omega :1<a+1) (geom_gt_len hp.two_le (by omega))
  have hY:1<G q (b+1):=lt_trans (by omega :1<b+1) (geom_gt_len hq.two_le (by omega))
  obtain ⟨hA,hP⟩:=pure_on_single hX hq h1
  obtain ⟨hB,hQ⟩:=pure_on_single hY hp h2
  exact ⟨_,_,hA,hB,hP,hQ⟩

/-- No number supported on exactly two distinct odd primes can be
sigma-closed. Therefore such a paid state cannot be a dead end. -/
theorem no_closed_pair {p q a b:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (hp2:p≠2) (hq2:q≠2) (ha:0<a) (hb:0<b):
    ¬(sig (p^a*q^b)).primeFactors⊆(p^a*q^b).primeFactors:=by
  intro hS
  obtain ⟨A,B,hA,hB,hP,hQ⟩:=closed_pair_pure hp hq hpq ha hb hS
  exact no_mutual_pure hp hq hpq hp2 hq2 (by omega) (by omega) hA hB hP hQ

theorem paid_pair_can_move {n p q a b Z k:ℕ} (hn:0<n)
    (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp2:p≠2) (hq2:q≠2)
    (ha:0<a) (hb:0<b)
    (h:RevisitCanonicalWalk.Walk true n (p^a*q^b) Z k):
    ∃r d:ℕ,RevisitDecision.Legal (p^a*q^b) Z r d:=by
  by_contra! hDead
  exact no_closed_pair hp hq hpq hp2 hq2 ha hb (RevisitStructural.dead_sigma_closed hn h hDead)

#print axioms pure_min_gate
#print axioms no_mutual_pure
#print axioms paid_pair_can_move
end OddClosedPairImpossible
