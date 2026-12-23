import SelfCycleResidual
namespace DescendantReserveDichotomy
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

def Rooted (p q r H : ℕ) : Prop :=
  0<H ∧ H.Coprime (p*q) ∧ H.Coprime 2 ∧ Den H ∣ r ∧
    ∀ s:ℕ, s.Prime → s∣H → s≤r

def Credit (p q K t H : ℕ) : Prop :=
  2^t ∣ sig H ∨ p^K ∣ sig H ∨ q^K ∣ sig H

theorem child_lt {r s:ℕ} (hr:r.Prime) (hr2:r≠2) (hs:s.Prime) (hs2:s≠2) (hd:s∣r+1):s<r:=by
  have hR:=hr.eq_two_or_odd.resolve_left hr2
  have hS:=hs.eq_two_or_odd.resolve_left hs2
  have he:2∣r+1:=by omega
  have hC:(2:ℕ).Coprime s:=(Nat.coprime_primes Nat.prime_two hs).mpr (Ne.symm hs2)
  have hh:2*s∣r+1:=hC.mul_dvd_of_dvd_of_dvd he hd
  have hh':2*s≤r+1:=Nat.le_of_dvd (Nat.succ_pos r) hh
  have hsP:=hs.two_le
  omega

theorem root_self {p q r:ℕ} (hp:p.Prime) (hq:q.Prime) (hr:r.Prime) (hrp:r≠p) (hrq:r≠q) (hr2:r≠2):
    Rooted p q r r:=by
  refine ⟨hr.pos,RootPairCoupon.root_coprime hp hq hr hrp hrq,(Nat.coprime_primes hr Nat.prime_two).mpr hr2,?_,?_⟩
  · exact (ResidualPoweredCoupon.paid_iff hr.pos hr.pos).mpr (dvd_mul_right r _)
  · intro s hs hd
    exact Nat.le_of_dvd hr.pos hd

theorem attach {p q r s H:ℕ} (hp:p.Prime) (hq:q.Prime) (hr:r.Prime)
    (hrp:r≠p) (hrq:r≠q) (hr2:r≠2) (hsr:s<r) (hd:s∣r+1)
    (hH:Rooted p q s H) : Rooted p q r (r*H) := by
  obtain ⟨hH0,hHC,hH2,hPaid,hBound⟩:=hH
  have hRC:r.Coprime H:=(hr.coprime_iff_not_dvd).mpr (fun h=> (not_le_of_gt hsr) (hBound r hr h))
  have hSelf:=root_self hp hq hr hrp hrq hr2
  have hPay: H∣(r+1)*sig H:=(ResidualPoweredCoupon.paid_iff hH0 (Nat.succ_pos r)).mp (hPaid.trans hd)
  refine ⟨Nat.mul_pos hr.pos hH0,hSelf.2.1.mul_left hHC,hSelf.2.2.1.mul_left hH2,?_,?_⟩
  · apply (ResidualPoweredCoupon.paid_iff (Nat.mul_pos hr.pos hH0) hr.pos).mpr
    rw [sigmul hRC,sigprime hr,←mul_assoc]
    simpa [mul_assoc] using Nat.mul_dvd_mul_left r hPay
  · intro z hz hzD
    rcases hz.dvd_mul.mp hzD with hzD|hzD
    · exact Nat.le_of_dvd hr.pos hzD
    · exact (hBound z hz hzD).trans hsr.le

theorem factorial_bound {n B M:ℕ} (hn:0<n)
    (h:∀ s:ℕ,s.Prime→s∣n→s≤B∧v s n≤M) : n≤B.factorial^M := by
  apply Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _)
  apply (Nat.factorization_le_iff_dvd hn.ne' (pow_pos (Nat.factorial_pos _) M).ne').mp
  intro s
  by_cases hp:s.Prime
  · by_cases hd:s∣n
    · obtain ⟨hB,hM⟩:=h s hp hd
      have hD:s∣B.factorial:=Nat.dvd_factorial hp.pos hB
      have hD2:s^M∣B.factorial^M:=pow_dvd_pow_of_dvd hD _
      have hV: M≤v s (B.factorial^M):=(hp.pow_dvd_iff_le_factorization (pow_pos (Nat.factorial_pos _) M).ne').mp hD2
      exact hM.trans hV
    · change n.factorization s≤(B.factorial^M).factorization s
      rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · change n.factorization s≤(B.factorial^M).factorization s
    rw [(Nat.factorization_eq_zero_iff n s).mpr (Or.inl hp)]
    exact Nat.zero_le _

end DescendantReserveDichotomy

namespace DescendantPoweredReserve
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open DescendantReserveDichotomy
set_option maxHeartbeats 10000000

def stockBound (p q K M : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => (max (max p q) (max 2 (stockBound p q K M t))).factorial ^ (max (max K M) (t+1))

/-- A paid odd block, leaving an unused prime with at least M paid
copies. The product divisibility is the exact residual ledger,
not merely a count of copies in the original source. -/
def Reserve (p q r M H : ℕ) : Prop :=
  ∃ s:ℕ,s.Prime ∧ s≠2 ∧ s≠p ∧ s≠q ∧ s≤r ∧ H.Coprime s ∧
    s^M*H∣r*sig H

theorem reserve_attach {p q r s M H:ℕ} (hr:r.Prime)
    (hsr:s<r) (hPay:s∣r+1) (hH:Rooted p q s H)
    (hR:Reserve p q s M H):Reserve p q r M (r*H):=by
  obtain ⟨z,hz,hz2,hzp,hzq,hzs,hHC,hDebt⟩:=hR
  have hRC:r.Coprime H:=(hr.coprime_iff_not_dvd).mpr (fun h=>(not_le_of_gt hsr) (hH.2.2.2.2 r hr h))
  have hrz:r.Coprime z:=(Nat.coprime_primes hr hz).mpr (by omega)
  refine ⟨z,hz,hz2,hzp,hzq,hzs.trans hsr.le,hrz.mul_left hHC,?_⟩
  rw [sigmul hRC,sigprime hr,show z^M*(r*H)=r*(z^M*H) by ring]
  exact Nat.mul_dvd_mul_left r (hDebt.trans (Nat.mul_dvd_mul hPay (dvd_refl _)))

/-- Every sufficiently large root yields either enough low binary
credit, a high target charge, or a fully paid yet unspent powered
descendant. The latter can be used for independent LTE steering. -/
theorem large_root_reserve {p q K M:ℕ} (hp:p.Prime) (hq:q.Prime):
    ∀ t r : ℕ, r.Prime → r ≠ p → r ≠ q → r ≠ 2 → stockBound p q K M t < r →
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
    let B:=max (max p q) (max 2 (stockBound p q K M t))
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
    have hBig:∃ s:ℕ,s.Prime∧s∣r+1∧s≠2∧s≠p∧s≠q∧
        (stockBound p q K M t<s∨M≤v s (r+1)):=by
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
      have hSmall:=factorial_bound (Nat.succ_pos r) hBound
      change B.factorial^E<r at hLarge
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

#print axioms large_root_reserve
end DescendantPoweredReserve
