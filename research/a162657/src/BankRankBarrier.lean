import WheelRankCube
namespace BankRankBarrier
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 12000000

def largeRank (H:ℕ):ℕ := (H.primeFactors.filter (fun r=>5≤r)).card

theorem product_cube {S:Finset ℕ} (hS:PrimeSet S) (h5:∀r∈S,5≤r) (a:ℕ→ℕ) :
    let H:=PowProd (insert 2 (insert 3 S)) a
    sig H^3≤54*(max 1 S.card)*H^3:=by
  classical
  dsimp only
  let T:=insert 3 S
  let U:=insert 2 T
  have h3not:3∉S:=fun h=>by have:=h5 3 h;omega
  have h2not:2∉T:=by
    intro h
    rcases mem_insert.mp h with h|h
    · omega
    · have:=h5 2 h;omega
  have hT:PrimeSet T:=by
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact Nat.prime_three
    · exact hS r hr
  have hU:PrimeSet U:=by
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact Nat.prime_two
    · exact hT r hr
  have hP:PowProd U a=2^a 2*3^a 3*PowProd S a:=by
    unfold U T PowProd
    rw [prod_insert h2not,prod_insert h3not]
    ring
  have hSig:sig (PowProd U a)=G 2 (a 2+1)*G 3 (a 3+1)*sig (PowProd S a):=by
    rw [sigma_product hU]
    unfold U T
    rw [prod_insert h2not,prod_insert h3not,←sigma_product hS]
    ring
  have hG2:G 2 (a 2+1)≤2*2^a 2:=by
    have hh:=G_sub_one 2 (a 2+1) (by decide)
    rw [show 2-1=1 by decide,one_mul,pow_succ,mul_comm (2^a 2) 2] at hh
    omega
  have hG3:2*G 3 (a 3+1)≤3*3^a 3:=by
    have hh:=G_sub_one 3 (a 3+1) (by decide)
    rw [show 3-1=2 by decide,pow_succ,mul_comm (3^a 3) 3] at hh
    omega
  have h23:G 2 (a 2+1)*G 3 (a 3+1)≤3*(2^a 2*3^a 3):=by
    apply Nat.le_of_mul_le_mul_left _ (by decide :0<2)
    calc
      _=G 2 (a 2+1)*(2*G 3 (a 3+1)):=by ring
      _≤(2*2^a 2)*(3*3^a 3):=Nat.mul_le_mul hG2 hG3
      _=_:=by ring
  have hC:=WheelRankCube.cube_bound hS h5 a
  change sig (PowProd U a)^3≤_
  rw [hSig,hP,mul_pow]
  have hh:=Nat.pow_le_pow_left h23 3
  calc
    _≤(3*(2^a 2*3^a 3))^3*(2*max 1 S.card*(PowProd S a)^3):=Nat.mul_le_mul hh hC
    _=_:=by ring

/-- All integer auxiliary blocks, with arbitrarily large powered
exponents, have cubed abundancy at most 54 times their large rank. -/
theorem integer_cube {H:ℕ} (hH:0<H):
    sig H^3≤54*(max 1 (largeRank H))*H^3:=by
  classical
  let S:=H.primeFactors.filter (fun r=>5≤r)
  let U:=insert 2 (insert 3 S)
  let a:=H.factorization
  have hS:PrimeSet S:=fun r hr=>(Nat.mem_primeFactors.mp (mem_filter.mp hr).1).1
  have h5:∀r∈S,5≤r:=fun r hr=>(mem_filter.mp hr).2
  have hSub:H.primeFactors⊆U:=by
    intro r hr
    have hP:=(Nat.mem_primeFactors.mp hr).1
    by_cases h:r=2
    · subst r;exact mem_insert_self _ _
    by_cases h':r=3
    · subst r;exact mem_insert_of_mem (mem_insert_self _ _)
    have hr5:5≤r:=by
      have h2:=hP.two_le
      by_contra! hn
      have h4:r=4:=by omega
      rw [h4] at hP
      exact (by decide :¬Nat.Prime 4) hP
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hr,hr5⟩))
  have hU:PrimeSet U:=by
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact Nat.prime_two
    rcases mem_insert.mp hr with rfl|hr
    · exact Nat.prime_three
    · exact hS r hr
  have hP:PowProd U a=H:=by
    unfold PowProd
    calc
      _=∏ r∈H.primeFactors,r^a r:=by
        symm
        apply prod_subset hSub
        intro r hr hne
        have hz:a r=0:=Nat.factorization_eq_zero_of_not_dvd (fun hd=>hne (Nat.mem_primeFactors.mpr ⟨hU r hr,hd,hH.ne'⟩))
        rw [hz,pow_zero]
      _=H:=(Nat.prod_primeFactors_pow_factorization hH.ne').symm
  have hh:=product_cube hS h5 a
  change sig (PowProd U a)^3≤54*(max 1 S.card)*(PowProd U a)^3 at hh
  rw [hP] at hh
  exact hh

/-- Rank lower bound for an index carrying p^j when at most D units
of denominator debt can be funded. No assumption on auxiliary topology,
binary exponent, or number of powered rows. -/
theorem rank_constraint {H p j D:ℕ} (hH:0<H)
    (hCredit:p^j*H≤D*sig H):
    p^(3*j)≤54*D^3*max 1 (largeRank H):=by
  have hC:=integer_cube hH
  have hPow:=Nat.pow_le_pow_left hCredit 3
  rw [mul_pow,mul_pow,←pow_mul,mul_comm j 3] at hPow
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hH 3)
  calc
    _≤D^3*sig H^3:=hPow
    _≤D^3*(54*(max 1 (largeRank H))*H^3):=Nat.mul_le_mul_left _ hC
    _=_:=by ring

/-- For q+1=K*p, the original length-two q-row can fund at most K
units of auxiliary debt after excluding p. Positive p-credit costs
cubic rank in p/K, regardless of helper powers or cycles. -/
theorem unshifted_rank {p q K H D U j:ℕ} (hp:p.Prime)
    (hH:0<H) (hU:0<U) (_hD:0<D) (hQ:q+1=K*p)
    (hDC:D.Coprime p) (hPay:D∣G q 2)
    (hRatio:sig H*D=p^j*U*H):
    p^(3*j)≤54*K^3*max 1 (largeRank H):=by
  have hStock:D∣K*p:=by simpa [G,Finset.sum_range_succ,add_comm,hQ] using hPay
  have hK:D∣K:=hDC.dvd_of_dvd_mul_right hStock
  have hK0:0<K:=by have h:=hp.pos;by_contra! hh;rw [show K=0 by omega,zero_mul] at hQ;omega
  have hLe:=Nat.le_of_dvd hK0 hK
  apply rank_constraint hH
  calc
    _≤p^j*U*H:=Nat.mul_le_mul_right H (Nat.le_mul_of_pos_right _ hU)
    _=D*sig H:=by rw [←hRatio,mul_comm]
    _≤K*sig H:=Nat.mul_le_mul_right _ hLe

theorem safe_rank {p q H D U j:ℕ} (hp:p.Prime) (hp13:13≤p) (hj:0<j)
    (hH:0<H) (hU:0<U) (hD:0<D) (hQ:q+1=2*p)
    (hDC:D.Coprime p) (hPay:D∣G q 2)
    (hRatio:sig H*D=p^j*U*H):
    p^3≤432*largeRank H:=by
  have h:=unshifted_rank hp hH hU hD hQ hDC hPay hRatio
  norm_num at h
  have hP:p^3≤p^(3*j):=Nat.pow_le_pow_right hp.pos (by omega)
  have h13:13^3≤p^3:=Nat.pow_le_pow_left hp13 3
  have hRank:1≤largeRank H:=by
    by_contra! hh
    rw [show largeRank H=0 by omega] at h
    norm_num at h h13
    omega
  rw [max_eq_right hRank] at h
  exact hP.trans h
#print axioms integer_cube
#print axioms rank_constraint
#print axioms safe_rank
end BankRankBarrier
