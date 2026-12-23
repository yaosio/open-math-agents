import BoundedBlockBudget
namespace CyclicBlockWalk
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 10000000

def row (p e:ℕ):ℚ:=(G p (e+1):ℚ)/(p:ℚ)^e

theorem row_bounds {p e:ℕ} (hp:2≤p):0≤row p e∧row p e≤(p:ℚ)/((p:ℚ)-1):=by
  have hpQ:(2:ℚ)≤p:=by exact_mod_cast hp
  have hp1:0<(p:ℚ)-1:=by linarith
  have hGeo:=geom_sum_mul (p:ℚ) (e+1)
  have heq:(G p (e+1):ℚ)*((p:ℚ)-1)=(p:ℚ)^(e+1)-1:=by simpa [G] using hGeo
  refine ⟨by unfold row;positivity,?_⟩
  unfold row
  apply (div_le_div_iff₀ (by positivity) hp1).2
  rw [heq,pow_succ];linarith

theorem ratio_rows {m:ℕ} (hm:0<m):(sig m:ℚ)/m=∏p∈m.primeFactors,row p (m.factorization p):=by
  have hS:PrimeSet m.primeFactors:=fun p hp=>(Nat.mem_primeFactors.mp hp).1
  have hPow:PowProd m.primeFactors m.factorization=m:=(Nat.prod_primeFactors_pow_factorization hm.ne').symm
  have hSig:=sigma_product hS m.factorization
  rw [hPow] at hSig
  unfold row
  rw [Finset.prod_div_distrib]
  simp_rw [←Nat.cast_pow]
  rw [←Nat.cast_prod,←Nat.cast_prod,←hSig]
  change (sig m:ℚ)/m=(sig m:ℚ)/PowProd m.primeFactors m.factorization
  rw [hPow]

theorem sig_strict {H:ℕ} (hH:1<H):H<sig H:=by
  have hp:0<H:=by omega
  have hSub:({1,H}:Finset ℕ)⊆H.divisors:=by
    intro d hd
    rcases mem_insert.mp hd with rfl|hh
    · exact Nat.one_mem_divisors.mpr hp.ne'
    · have h:d=H:=mem_singleton.mp hh
      subst d; exact Nat.mem_divisors_self _ hp.ne'
  have hsum:=sum_le_sum_of_subset_of_nonneg (f:=fun d:ℕ=>d) hSub (fun _ _ _=>Nat.zero_le _)
  rw [sum_pair (by omega : (1:ℕ)≠H)] at hsum
  unfold sig
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  omega

theorem step_strict {Z Z' H:ℕ} (hZ:0<Z) (hH:1<H) (hEq:Z'*H=Z*sig H): Z<Z':=by
  by_contra! hn
  have hh:=Nat.mul_le_mul_right H hn
  rw [hEq] at hh
  have hlt:=Nat.mul_lt_mul_of_pos_left (sig_strict hH) hZ
  omega

theorem actual_anchor {Z Z' H K:ℕ} (hZ:0<Z) (hH:1<H) (hK:0<K)
    (hCard:H.primeFactors.card≤K) (hEq:Z'*H=Z*sig H):∃r∈H.primeFactors,r≤K*(Z+1):=by
  have hHQ:0<(H:ℚ):=by exact_mod_cast (show 0<H by omega)
  have hRatio:(Z':ℚ)=(Z:ℚ)*((sig H:ℚ)/H):=by
    rw [←mul_div_assoc]
    exact (eq_div_iff hHQ.ne').2 (by exact_mod_cast hEq)
  rw [ratio_rows (by omega :0<H)] at hRatio
  exact PaidBlockAnchor.small_anchor hZ hK (step_strict hZ hH hEq) H.primeFactors hCard
    (fun r hr=>(Nat.mem_primeFactors.mp hr).1.two_le) (fun r=>row r (H.factorization r))
    (fun r hr=>row_bounds (Nat.mem_primeFactors.mp hr).1.two_le) hRatio

/-- Disjoint simultaneously funded blocks, each of rank at most K.
A block can contain a genuine internally financed cycle; no assumption
of individual prime-power financing is imposed. -/
inductive Walk (F K:ℕ):ℕ→ℕ→ℕ→Prop
  | start : Walk F K 1 F 0
  | next {R Z N H Z':ℕ} (hP:Walk F K R Z N) (hH:1<H)
      (hCard:H.primeFactors.card≤K) (hC:R.Coprime H)
      (hEq:Z'*H=Z*sig H):Walk F K (R*H) Z' (N+1)

theorem invariant {F K R Z N} (hF:0<F) (hK:0<K) (hP:Walk F K R Z N):
    0<R∧0<Z∧F+N≤Z∧F*sig R=Z*R∧R.primeFactors.card≤K*N∧
    ∃A:Finset ℕ,A⊆R.primeFactors∧A.card=N∧∀r∈A,r≤K*(Z+1) := by
  induction hP with
  | start => exact ⟨by decide,hF,by omega,by simp [sig],by simp,∅,by simp,by simp,by simp⟩
  | @next R Z N H Z' hP hH hCard hC hEq ih =>
    obtain ⟨hR,hZ,hFN,hLedger,hRank,A,hAR,hAN,hA⟩:=ih
    have hStrict:=step_strict hZ hH hEq
    have hHp:0<H:=by omega
    have hNewSupport: (R*H).primeFactors=R.primeFactors∪H.primeFactors:=Nat.primeFactors_mul hR.ne' hHp.ne'
    have hDisj:=hC.disjoint_primeFactors
    obtain ⟨r,hr,hrZ⟩:=actual_anchor hZ hH hK hCard hEq
    have hrA:r∉A:=fun h=>(Finset.disjoint_left.mp hDisj (hAR h)) hr
    refine ⟨Nat.mul_pos hR hHp,by omega,by omega,?_,?_,insert r A,?_,?_,?_⟩
    · rw [sigmul hC,←mul_assoc,hLedger]
      calc
        Z*R*sig H=(Z*sig H)*R:=by ring
        _=_:=by rw [←hEq];ring
    · rw [hNewSupport,card_union_of_disjoint hDisj,Nat.mul_succ]
      omega
    · intro j hj
      rw [hNewSupport]
      rcases mem_insert.mp hj with rfl|hj
      · exact mem_union_right _ hr
      · exact mem_union_left _ (hAR hj)
    · rw [card_insert_of_notMem hrA,hAN]
    · intro j hj
      have hle:K*(Z+1)≤K*(Z'+1):=Nat.mul_le_mul_left _ (by omega)
      rcases mem_insert.mp hj with rfl|hj
      · exact hrZ.trans hle
      · exact (hA j hj).trans hle

/-- Total number of disjoint paid blocks and total prime rank are bounded
by the final residual, even if each block is genuinely cyclic. -/
theorem rank_by_residual {F K R Z N} (hF:0<F) (hK:0<K) (hP:Walk F K R Z N):
    N≤K*(Z+1)∧R.primeFactors.card≤K^2*(Z+1):=by
  obtain ⟨hR,hZ,hFN,hLedger,hRank,A,hAR,hAN,hA⟩:=invariant hF hK hP
  have hSub:A⊆Icc 1 (K*(Z+1)):=by
    intro r hr
    exact mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp (hAR hr)).1.pos,hA r hr⟩
  have hN:=card_le_card hSub
  rw [hAN,Nat.card_Icc] at hN
  have hN':N≤K*(Z+1):=by omega
  refine ⟨hN',hRank.trans ?_⟩
  rw [pow_two,mul_assoc]
  exact Nat.mul_le_mul_left _ hN'

#print axioms rank_by_residual
end CyclicBlockWalk
