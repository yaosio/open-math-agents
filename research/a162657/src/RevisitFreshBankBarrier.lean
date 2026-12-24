import RevisitCoupledGateBarrier
import RevisitSelfStock
namespace RevisitFreshBankBarrier
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 9000000

theorem sig_gt {B:ℕ} (hB:1<B):B<sig B:=by
  rw [ArithmeticFunction.sigma_one_apply]
  have hS:({1,B}:Finset ℕ)⊆B.divisors:=by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have hSum:=sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => Nat.zero_le i)
  rw [sum_pair (show (1:ℕ)≠B by omega)] at hSum
  omega

/-- Buying any nontrivial fresh funded bank from a maximum
one-clear state cannot give the cleared target a credit
divisible by the entire current row length. This forbids
zero-sum collections of fresh-prime credits, regardless of
which old geometric factors the bank consumes. -/
theorem fresh_bank_kept_no_multiple {n p t M W B g:ℕ}
    (hn:0<n) (ht:t.Prime)
    (h:Reach n M W) (hT:v t W=0) (hB:1<B) (hC:M.Coprime B) (hPay:B∣W)
    (hKept:G t (v t M+1)∣(W/B)*G t g)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    ¬g∣v t (sig B):=by
  obtain ⟨K,hW⟩:=hPay
  have hM:0<M:=(invariant hn h).1
  have hW0:0<W:=(invariant hn h).2.1
  have hK:0<K:=by
    by_contra! hh
    have hz:K=0:=by omega
    rw [hW,hz,mul_zero] at hW0
    omega
  have hOld:Reach n M (K*B):=by rwa [mul_comm,←hW]
  obtain ⟨j,hBank⟩:=RevisitSelfStock.self_stock B (by omega)
  have hUp:=RevisitBankTransplant.transplant hn hBank hOld hC
  have hNew:Reach n (M*B) (sig B*K):=by rwa [mul_comm (sig B) K]
  have hStart:Reach n M (B*K):=by rwa [←hW]
  have hT':v t (B*K)=0:=by rwa [←hW]
  have hBnot:¬t∣B:=by
    intro hh
    have hs:=ht.factorization_pos_of_dvd hW0.ne' (hh.trans (hW ▸ dvd_mul_right B K))
    change 0<v t W at hs
    omega
  have hSame:v t M=v t (M*B):=by
    have hz:v t B=0:=Nat.factorization_eq_zero_of_not_dvd hBnot
    rw [v_mul hM (by omega),hz,add_zero]
  have hMax':∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤B*K:=by rw [←hW];exact hMax
  intro hDiv
  have hKform:W/B=K:=by rw [hW,Nat.mul_div_cancel_left _ (by omega:0<B)]
  rw [hKform] at hKept
  exact RevisitCoupledGateBarrier.coupled_gate_obstruction hn ht hK (sig_gt hB)
    hStart hNew hT' hSame hKept hMax' hDiv

theorem fresh_bank_no_multiple {n p t M W B:ℕ}
    (hn:0<n) (ht:t.Prime)
    (h:Reach n M W) (hT:v t W=0) (hB:1<B) (hC:M.Coprime B) (hPay:B∣W)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):
    ¬(v t M+1)∣v t (sig B):=by
  exact fresh_bank_kept_no_multiple hn ht h hT hB hC hPay (dvd_mul_left _ _) hMax

/-- A zero-sum subset of any L elements, modulo L.
This is just the prefix-sum pigeonhole argument, in a form
that preserves the original elements and their labels. -/
theorem zero_sum_subset (S:Finset ℕ) (a:ℕ→ℕ) {L:ℕ} (hL:0<L)
    (hCard:L≤S.card):∃U:Finset ℕ,U⊆S∧U.Nonempty∧L∣∑r∈U,a r:=by
  classical
  let f(i:ℕ):ℕ:=if hi:i<S.card then S.orderEmbOfFin rfl ⟨i,hi⟩ else 0
  have hf (i:ℕ) (hi:i<S.card):f i∈S:=by
    unfold f
    rw [dif_pos hi]
    exact S.orderEmbOfFin_mem rfl ⟨i,hi⟩
  have hfInj (i j:ℕ) (hi:i<S.card) (hj:j<S.card) (hEq:f i=f j):i=j:=by
    unfold f at hEq
    rw [dif_pos hi,dif_pos hj] at hEq
    exact congrArg Fin.val ((S.orderEmbOfFin rfl).injective hEq)
  let A(i:ℕ):ℕ:=∑k∈range i,a (f k)
  have hCards:(range L).card<(range (L+1)).card:=by simp
  obtain ⟨i,hi,j,hj,hne,hEq⟩:=exists_ne_map_eq_of_card_lt_of_maps_to hCards
    (f:=fun i=>A i % L) (fun x _=>mem_range.mpr (Nat.mod_lt _ hL))
  have hI:i≤L:=by have hh:=mem_range.mp hi;omega
  have hJ:j≤L:=by have hh:=mem_range.mp hj;omega
  have aux(x y:ℕ) (hxy:x<y) (hy:y≤L) (hEq:A x%L=A y%L):∃U:Finset ℕ,U⊆S∧U.Nonempty∧L∣∑r∈U,a r:=by
    let T:=Ico x y
    let U:=T.image f
    have hT (k:ℕ) (hk:k∈T):k<S.card:=by have hh:=mem_Ico.mp hk;omega
    have hUS:U⊆S:=by
      intro r hr
      obtain ⟨k,hk,rfl⟩:=mem_image.mp hr
      exact hf k (hT k hk)
    have hNE:U.Nonempty:=(nonempty_Ico.mpr hxy).image f
    have hInj:Set.InjOn f ↑T:=fun i hi j hj he=>hfInj i j (hT i hi) (hT j hj) he
    have hSum:∑r∈U,a r=∑k∈T,a (f k):=sum_image hInj
    have hP:A x+(∑k∈T,a (f k))=A y:=sum_range_add_sum_Ico _ hxy.le
    have hMod:A x+0 ≡ A x+(∑k∈T,a (f k)) [MOD L]:=by
      rw [add_zero,hP]
      exact hEq
    have hZ:=Nat.ModEq.add_left_cancel (Nat.ModEq.refl (A x)) hMod
    exact ⟨U,hUS,hNE,by rw [hSum];exact Nat.modEq_zero_iff_dvd.mp hZ.symm⟩
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact aux i j hlt hJ hEq
  · exact aux j i hlt hI hEq.symm

/-- The number of distinct fresh stock primes is strictly
smaller than the length of the cleared target row. Otherwise
some nonempty subset has total credit zero modulo that length,
can be purchased and immediately discharged at higher stock. -/
theorem fresh_rank_bound_of_kept {n p t M W g:ℕ}
    (hn:0<n) (ht:t.Prime) (h:Reach n M W) (hT:v t W=0)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W)
    (S:Finset ℕ) (hS:∀r∈S,r.Prime∧¬r∣M∧r∣W)
    (hg:0<g)
    (hKeep:∀U:Finset ℕ,U⊆S→G t (v t M+1)∣(W/(∏r∈U,r))*G t g):
    S.card<g:=by
  classical
  by_contra! hBig
  obtain ⟨U,hUS,hUN,hDiv⟩:=zero_sum_subset S (fun r=>v t (r+1)) hg hBig
  let B:=∏r∈U,r
  have hB:1<B:=by
    obtain ⟨r,hr⟩:=hUN
    have hR:r∣B:=Finset.dvd_prod_of_mem (f:=id) hr
    have hB0:0<B:=Finset.prod_pos (fun r hr=>(hS r (hUS hr)).1.pos)
    exact (hS r (hUS hr)).1.one_lt.trans_le (Nat.le_of_dvd hB0 hR)
  have hC:M.Coprime B:=by
    apply (Nat.Coprime.prod_left (fun r hr=>((hS r (hUS hr)).1.coprime_iff_not_dvd).mpr (hS r (hUS hr)).2.1)).symm
  have hW0:0<W:=(invariant hn h).2.1
  have hSub:U⊆W.primeFactors:=fun r hr=>Nat.mem_primeFactors.mpr ⟨(hS r (hUS hr)).1,(hS r (hUS hr)).2.2,hW0.ne'⟩
  have hPay:B∣W:=(prod_dvd_prod_of_subset U W.primeFactors _ hSub).trans (Nat.prod_primeFactors_dvd _)
  have hSig:sig B=∏r∈U,(r+1):=by
    unfold B
    rw [ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma]
    · exact prod_congr rfl (fun r hr=>sigprime (hS r (hUS hr)).1)
    · intro r hr s hs hne
      exact (Nat.coprime_primes (hS r (hUS hr)).1 (hS s (hUS hs)).1).mpr hne
  have hCredit:v t (sig B)=∑r∈U,v t (r+1):=by
    rw [hSig]
    unfold v
    rw [Nat.factorization_prod_apply (fun r _=>Nat.succ_ne_zero r)]
  exact fresh_bank_kept_no_multiple hn ht h hT hB hC hPay (hKeep U hUS) hMax (by rwa [hCredit])

theorem fresh_rank_bound {n p t M W:ℕ}
    (hn:0<n) (ht:t.Prime) (h:Reach n M W) (hT:v t W=0)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W)
    (S:Finset ℕ) (hS:∀r∈S,r.Prime∧¬r∣M∧r∣W):
    S.card<v t M+1:=by
  exact fresh_rank_bound_of_kept hn ht h hT hMax S hS (by omega) (fun _ _=>dvd_mul_left _ _)

/-- Fresh stock primes whose complete purchase does not harm the
old gate have rank strictly smaller than that gate, not merely
smaller than the row length. -/
theorem fresh_rank_bound_nonessential {n p t M W g:ℕ}
    (hn:0<n) (ht:t.Prime) (h:Reach n M W) (hT:v t W=0)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W)
    (S:Finset ℕ) (hS:∀r∈S,r.Prime∧¬r∣M∧r∣W)
    (hg:0<g) (hOld:G t (v t M+1)∣W*G t g)
    (hNonessential:∀r∈S,¬r∣G t (v t M+1)):
    S.card<g:=by
  classical
  apply fresh_rank_bound_of_kept hn ht h hT hMax S hS hg
  intro U hUS
  let B:=∏r∈U,r
  have hB:0<B:=prod_pos (fun r hr=>(hS r (hUS hr)).1.pos)
  have hW0:0<W:=(invariant hn h).2.1
  have hSub:U⊆W.primeFactors:=fun r hr=>Nat.mem_primeFactors.mpr ⟨(hS r (hUS hr)).1,(hS r (hUS hr)).2.2,hW0.ne'⟩
  have hPay:B∣W:=(prod_dvd_prod_of_subset U W.primeFactors _ hSub).trans (Nat.prod_primeFactors_dvd _)
  have hC:B.Coprime (G t (v t M+1)):=Nat.Coprime.prod_left
    (fun r hr=>((hS r (hUS hr)).1.coprime_iff_not_dvd).mpr (hNonessential r (hUS hr)))
  change G t (v t M+1)∣(W/B)*G t g
  apply hC.symm.dvd_of_dvd_mul_right
  calc
    G t (v t M+1)∣W*G t g:=hOld
    _=(W/B*G t g)*B:=by rw [mul_assoc,mul_comm (G t g) B,←mul_assoc,Nat.div_mul_cancel hPay]

#print axioms sig_gt
#print axioms fresh_bank_kept_no_multiple
#print axioms fresh_bank_no_multiple
#print axioms zero_sum_subset
#print axioms fresh_rank_bound_of_kept
#print axioms fresh_rank_bound
#print axioms fresh_rank_bound_nonessential
end RevisitFreshBankBarrier
