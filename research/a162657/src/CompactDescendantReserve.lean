import PrimitiveDescendantSeed
namespace CompactDescendantReserve
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open DescendantReserveDichotomy DescendantPoweredReserve
set_option maxHeartbeats 14000000

/-- Branching is already useful: if a root's numerator has many
eligible distinct prime factors, they can all be funded simultaneously
and each contributes one binary credit. -/
theorem many_children {p q r:ℕ} (hp:p.Prime) (hq:q.Prime) (hr:r.Prime)
    (hrp:r≠p) (hrq:r≠q) (hr2:r≠2) (V:Finset ℕ)
    (hV:∀s∈V,s.Prime∧s∣r+1∧s≠2∧s≠p∧s≠q):
    ∃H:ℕ,Rooted p q r H∧2^V.card∣sig H:=by
  classical
  let R:=∏ s∈V,s
  have hR:0<R:=Finset.prod_pos (fun s hs=>(hV s hs).1.pos)
  have hRC:R.Coprime (p*q):=Nat.Coprime.prod_left (fun s hs=>RootPairCoupon.root_coprime hp hq (hV s hs).1 (hV s hs).2.2.2.1 (hV s hs).2.2.2.2)
  have hR2:R.Coprime 2:=Nat.Coprime.prod_left (fun s hs=>(Nat.coprime_primes (hV s hs).1 Nat.prime_two).mpr (hV s hs).2.2.1)
  have hrR:r.Coprime R:=Nat.Coprime.prod_right (fun s hs=>(Nat.coprime_primes hr (hV s hs).1).mpr (by have hh:=child_lt hr hr2 (hV s hs).1 (hV s hs).2.2.1 (hV s hs).2.1;omega))
  have hD:R∣r+1:=(Finset.prod_dvd_prod_of_subset V (r+1).primeFactors id (fun s hs=>Nat.mem_primeFactors.mpr ⟨(hV s hs).1,(hV s hs).2.1,Nat.succ_ne_zero _⟩)).trans (Nat.prod_primeFactors_dvd _)
  have hSig:sig R=∏s∈V,(s+1):=by
    unfold R
    rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
    · exact Finset.prod_congr rfl (fun s hs=>sigprime (hV s hs).1)
    · intro s hs z hz hne;exact (Nat.coprime_primes (hV s hs).1 (hV z hz).1).mpr hne
  have hBin:2^V.card∣sig R:=by
    rw [hSig,←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro s hs
    have hh:=(hV s hs).1.eq_two_or_odd.resolve_left (hV s hs).2.2.1
    omega
  have hSelf:=root_self hp hq hr hrp hrq hr2
  refine ⟨r*R,⟨Nat.mul_pos hr.pos hR,hSelf.2.1.mul_left hRC,hSelf.2.2.1.mul_left hR2,?_,?_⟩,?_⟩
  · apply (ResidualPoweredCoupon.paid_iff (Nat.mul_pos hr.pos hR) hr.pos).mpr
    rw [sigmul hrR,sigprime hr]
    exact Nat.mul_dvd_mul_left r (dvd_mul_of_dvd_left hD _)
  · intro z hz hd
    rcases hz.dvd_mul.mp hd with h|h
    · exact Nat.le_of_dvd hr.pos h
    · have hz2:z≠2:=by intro h2;subst z;exact (Nat.prime_two.coprime_iff_not_dvd.mp hR2.symm) h
      exact (child_lt hr hr2 hz hz2 (h.trans hD)).le
  · rw [sigmul hrR];exact dvd_mul_of_dvd_right hBin _

theorem prime_factor_bound {n B E C:ℕ} (hn:0<n) (hB:0<B) (hC:n.primeFactors.card≤C)
    (h:∀s:ℕ,s.Prime→s∣n→s≤B∧v s n≤E):n≤B^(E*C):=by
  have hProd:n=∏s∈n.primeFactors,s^(v s n):=by
    have hh:=Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod,Nat.support_factorization] at hh
    exact hh.symm
  calc
    n=∏s∈n.primeFactors,s^(v s n):=hProd
    _≤∏_s∈n.primeFactors,B^E:=by
      apply Finset.prod_le_prod'
      intro s hs
      obtain ⟨hP,hD,_⟩:=Nat.mem_primeFactors.mp hs
      obtain ⟨h1,h2⟩:=h s hP hD
      exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right hB h2)
    _=B^(E*n.primeFactors.card):=by rw [Finset.prod_const,Nat.pow_mul]
    _≤B^(E*C):=Nat.pow_le_pow_right hB (Nat.mul_le_mul_left E hC)

/-- Counting distinct children as usable reserve replaces the
factorial iteration with a much smaller power recursion. -/
def compactBound (p q K M : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => (max (max p q) (max 2 (compactBound p q K M t))) ^ (max (max K M) (t+1)*(t+3))

theorem compact_large_root {p q K M:ℕ} (hp:p.Prime) (hq:q.Prime):
    ∀ t r : ℕ, r.Prime → r ≠ p → r ≠ q → r ≠ 2 → compactBound p q K M t < r →
      ∃ H:ℕ,Rooted p q r H∧(Credit p q K t H∨Reserve p q r M H) := by
  intro t
  induction t with
  | zero =>
    intro r hr _ _ _ _
    refine ⟨1,⟨by decide,Nat.coprime_one_left _,Nat.coprime_one_left _,?_,?_⟩,Or.inl (Or.inl (by simp))⟩
    · exact (ResidualPoweredCoupon.paid_iff (by decide :0<(1:ℕ)) hr.pos).mpr (one_dvd _)
    · intro s hs hd
      exact False.elim (hs.not_dvd_one hd)
  | succ t ih =>
    intro r hr hrp hrq hr2 hLarge
    let B:=max (max p q) (max 2 (compactBound p q K M t))
    let E:=max (max K M) (t+1)
    have hR:=root_self hp hq hr hrp hrq hr2
    by_cases hCredit:Credit p q K (t+1) r
    · exact ⟨r,hR,Or.inl hCredit⟩
    have hNo2:¬2^(t+1)∣r+1:=by
      intro h;apply hCredit;left;rwa [sigprime hr]
    have hNoP:¬p^K∣r+1:=by
      intro h;apply hCredit;right;left;rwa [sigprime hr]
    have hNoQ:¬q^K∣r+1:=by
      intro h;apply hCredit;right;right;rwa [sigprime hr]
    let V:Finset ℕ:=(r+1).primeFactors.filter (fun s=>s≠2∧s≠p∧s≠q)
    by_cases hMany:t+1≤V.card
    · obtain ⟨H,hH,hBin⟩:=many_children hp hq hr hrp hrq hr2 V (by
        intro s hs
        obtain ⟨hMem,hS⟩:=Finset.mem_filter.mp hs
        obtain ⟨hPr,hD,_⟩:=Nat.mem_primeFactors.mp hMem
        exact ⟨hPr,hD,hS.1,hS.2.1,hS.2.2⟩)
      exact ⟨H,hH,Or.inl (Or.inl ((pow_dvd_pow 2 hMany).trans hBin))⟩
    have hBig:∃ s:ℕ,s.Prime∧s∣r+1∧s≠2∧s≠p∧s≠q∧
        (compactBound p q K M t<s∨M≤v s (r+1)):=by
      by_contra hn
      push Not at hn
      have hBound:∀ s:ℕ,s.Prime→s∣r+1→s≤B∧v s (r+1)≤E:=by
        intro s hs hd
        by_cases h2:s=2
        · subst s
          refine ⟨by unfold B;omega,?_⟩
          have hLt:v 2 (r+1)<t+1:=by
            by_contra h;exact hNo2 ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr (Nat.le_of_not_gt h))
          unfold E;omega
        by_cases hP:s=p
        · subst s
          refine ⟨by unfold B;omega,?_⟩
          have hLt:v p (r+1)<K:=by
            by_contra h;exact hNoP ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr (Nat.le_of_not_gt h))
          unfold E;omega
        by_cases hQ:s=q
        · subst s
          refine ⟨by unfold B;omega,?_⟩
          have hLt:v q (r+1)<K:=by
            by_contra h;exact hNoQ ((hq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr (Nat.le_of_not_gt h))
          unfold E;omega
        have hh:=hn s hs hd h2 hP hQ
        obtain ⟨h1,h2'⟩:=hh
        constructor
        · unfold B;omega
        · unfold E;omega
      have hCover:(r+1).primeFactors⊆insert 2 (insert p (insert q V)):=by
        intro s hs
        by_cases h2:s=2
        · simp [h2]
        by_cases hP:s=p
        · simp [hP]
        by_cases hQ:s=q
        · simp [hQ]
        have hh:s∈V:=Finset.mem_filter.mpr ⟨hs,h2,hP,hQ⟩
        simp [hh]
      have hCard:(r+1).primeFactors.card≤t+3:=by
        have h1:=Finset.card_le_card hCover
        have h2:=Finset.card_insert_le 2 (insert p (insert q V))
        have h3:=Finset.card_insert_le p (insert q V)
        have h4:=Finset.card_insert_le q V
        omega
      have hB:0<B:=by unfold B;omega
      have hSmall:=prime_factor_bound (Nat.succ_pos r) hB hCard hBound
      change B^(E*(t+3))<r at hLarge
      omega
    obtain ⟨s,hs,hsD,hs2,hsp,hsq,hChoice⟩:=hBig
    have hsr:=child_lt hr hr2 hs hs2 hsD
    rcases hChoice with hBig|hPow
    · obtain ⟨H,hH,hC⟩:=ih s hs hsp hsq hs2 hBig
      have hAttach:=attach hp hq hr hrp hrq hr2 hsr hsD hH
      refine ⟨r*H,hAttach,?_⟩
      rcases hC with hC|hRes
      · left
        have hRH:r.Coprime H:=(hr.coprime_iff_not_dvd).mpr (fun h=>(not_le_of_gt hsr) (hH.2.2.2.2 r hr h))
        unfold Credit at *
        rw [sigmul hRH,sigprime hr]
        rcases hC with hC|hC|hC
        · left
          rw [pow_succ]
          have hParity:2∣r+1:=by have hh:=hr.eq_two_or_odd.resolve_left hr2;omega
          simpa [mul_comm] using Nat.mul_dvd_mul hParity hC
        · exact Or.inr (Or.inl (dvd_mul_of_dvd_right hC _))
        · exact Or.inr (Or.inr (dvd_mul_of_dvd_right hC _))
      · exact Or.inr (reserve_attach hr hsr hsD hH hRes)
    · refine ⟨r,hR,Or.inr ⟨s,hs,hs2,hsp,hsq,hsr.le,(Nat.coprime_primes hr hs).mpr (by omega),?_⟩⟩
      have hd:s^M∣r+1:=(hs.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr hPow
      rw [sigprime hr,mul_comm (s^M) r]
      exact Nat.mul_dvd_mul_left r hd

open ShortPoweredMenu PrimitiveDescendantSeed

theorem compact_short_dichotomy {p q K d r:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (hp3:3≤p) (hr:r.Prime) (hr2:r≠2) (hrp:r≠p) (hrq:r≠q)
    (hrD:r∣G q d) (hrBig:compactBound p q K (shortBudget p q) (shortBudget p q)<r):
    (∃ c:ℕ,∀a b:ℕ,0<a→0<b→d∣b+c+1→∃m:ℕ,0<m∧Den m=p^a*q^b) ∨
      ∃ H:ℕ,Rooted p q r H∧(p^K∣sig H∨q^K∣sig H):=by
  obtain ⟨H,hH,hChoice⟩:=compact_large_root (K:=K) (M:=shortBudget p q) hp hq (shortBudget p q) r hr hrp hrq hr2 hrBig
  obtain ⟨hHpos,hHC,hH2,hPaid,hBound⟩:=hH
  rcases hChoice with hCredit|hReserve
  · rcases hCredit with hBinary|hP|hQ
    · left
      have hDebt:H∣r*sig H:=(ResidualPoweredCoupon.paid_iff hHpos hr.pos).mp hPaid
      have hStock:2^(shortBudget p q)*H∣r*sig H:=(hH2.symm.pow_left _).mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hBinary _) hDebt
      exact short_budget_period hp hq hpq hp3 hr.pos hrD hHpos hHC Nat.prime_two (by omega) (by omega) hH2 hStock
    · exact Or.inr ⟨H,⟨hHpos,hHC,hH2,hPaid,hBound⟩,Or.inl hP⟩
    · exact Or.inr ⟨H,⟨hHpos,hHC,hH2,hPaid,hBound⟩,Or.inr hQ⟩
  · obtain ⟨s,hs,_hs2,hsp,hsq,_hsr,hHs,hStock⟩:=hReserve
    exact Or.inl (short_budget_period hp hq hpq hp3 hr.pos hrD hHpos hHC hs hsp hsq hHs hStock)

theorem compact_marked_period {p q K d ell:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (he:ell.Prime) (hqell:q<ell)
    (heBig:compactBound p q K (shortBudget p q) (shortBudget p q)<ell)
    (hd:1<d) (hSq:Squarefree d) (hOdd:Odd d) (heD:ell∣d) (hpD:p∣d) (hqD:q∣d):
    (∃ c:ℕ,∀a b:ℕ,0<a→0<b→d∣b+c+1→∃m:ℕ,0<m∧Den m=p^a*q^b) ∨
      ∃ r H:ℕ,r.Prime∧ell≤r∧r∣G q d∧¬p∣r+1∧¬q∣r+1∧Rooted p q r H∧(p^K∣sig H∨q^K∣sig H):=by
  obtain ⟨r,hr,hrL,hrD,hrP,hrQ⟩:=neutral_large_root hp hq hpq hp3 he hqell hd hSq hOdd heD hpD hqD (dvd_refl _)
  rcases compact_short_dichotomy (K:=K) hp hq hpq hp3 hr (by omega) (by omega) (by omega) hrD (by omega) with h|h
  · exact Or.inl h
  · obtain ⟨H,hRoot,hC⟩:=h
    exact Or.inr ⟨r,H,hr,hrL,hrD,hrP,hrQ,hRoot,hC⟩

#print axioms compact_short_dichotomy
#print axioms compact_marked_period
#print axioms compact_large_root
end CompactDescendantReserve
