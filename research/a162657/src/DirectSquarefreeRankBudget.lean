import RankThreeSaturationComplete
namespace DirectSquarefreeRankBudget
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 13000000

/-- Recursive credit-power cap in the starting stock size X=p^x.
The bound depends on rank k, not the chosen adjusted exponent. -/
def cap (C:ℕ) : ℕ→ℕ→ℕ
  | 0,_ => 1
  | k+1,X => let T:=(2^(k+1)+1)*C*X
             T*cap C k (X*T)

theorem cap_mono (C k:ℕ) : ∀X Y:ℕ,X≤Y→cap C k X≤cap C k Y:=by
  induction k with
  | zero=>intro X Y _;simp [cap]
  | succ k ih =>
    intro X Y h
    let TX:=(2^(k+1)+1)*C*X
    let TY:=(2^(k+1)+1)*C*Y
    have hT:TX≤TY:=Nat.mul_le_mul_left _ h
    change TX*cap C k (X*TX)≤TY*cap C k (Y*TY)
    exact Nat.mul_le_mul hT (ih _ _ (Nat.mul_le_mul h hT))

theorem odd_prod_nat (S:Finset ℕ) (h:∀r∈S,Odd r):Odd (∏r∈S,r):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert r S hr ih=>rw [prod_insert hr];exact (h _ (mem_insert_self _ _)).mul (ih (fun q hq=>h q (mem_insert_of_mem hq)))

/-- A finite collection of all-positive directly funded squarefree
receiver coupons at p≥5 has a smallest credit bounded solely by
its rank and starting source stock. The parity of the coupon
product excludes the troublesome odd-rank quotient equality. -/
theorem min_credit {p C x:ℕ} (hp:p.Prime) (hp5:5≤p) (hC:0<C) (_hx:0<x)
    (S:Finset ℕ) (hS:S.Nonempty) (w:ℕ→ℕ)
    (hW:∀r∈S,r.Prime∧0<w r∧p^(w r)∣r+1)
    (hFund:(∏r∈S,r)∣C*G p (x+∑r∈S,w r)):
    ∃r0∈S, (∀r∈S,w r0≤w r) ∧ p^(w r0)≤(2^S.card+1)*C*p^x:=by
  classical
  obtain ⟨r0,hr0,hMin⟩:=Finset.exists_min_image S w hS
  let k:=S.card
  let j:=∑r∈S,w r
  let R:=∏r∈S,r
  let X:=p^x
  let P:=p^j
  let Q:=p^(w r0)
  have hR:0<R:=Finset.prod_pos (fun r hr=>(hW r hr).1.pos)
  have hX:0<X:=pow_pos hp.pos _
  have hP:0<P:=pow_pos hp.pos _
  have hQ:0<Q:=pow_pos hp.pos _
  have hj:w r0≤j:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) hr0
  have hPQ:Q∣P:=pow_dvd_pow p hj
  have hProd:P≤2^k*R:=by
    unfold P j R k
    rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_const,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro r hr
    have hh:=Nat.le_of_dvd (Nat.succ_pos r) (hW r hr).2.2
    have hr2:2≤r:=(hW r hr).1.two_le
    omega
  have hGeo:=G_sub_one p (x+j) hp.pos
  have hXP:p^(x+j)=X*P:=pow_add _ _ _
  have hD:R∣C*(X*P-1):=by
    rw [←hXP,←hGeo,show C*((p-1)*G p (x+j))=(C*G p (x+j))*(p-1) by ring]
    exact dvd_mul_of_dvd_left hFund _
  let t:=C*(X*P-1)/R
  have ht:t*R=C*(X*P-1):=Nat.div_mul_cancel hD
  have hEq:t*R+C=C*(X*P):=by
    rw [ht]
    calc
      _=C*(X*P-1)+C*1:=by simp
      _=C*(X*P-1+1):=by ring
      _=_:=by rw [show X*P-1+1=X*P by have hh:=Nat.mul_pos hX hP;omega]
  have htCap:t≤2^k*C*X:=by
    apply Nat.le_of_mul_le_mul_right _ hR
    rw [ht]
    calc
      _≤C*(X*P):=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _≤C*(X*(2^k*R)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hProd)
      _=_:=by ring
  have hOddR:Odd R:=by
    apply odd_prod_nat
    intro r hr
    obtain ⟨hPr,hw0,hD⟩:=hW r hr
    have hr2:r≠2:=by
      intro he
      subst r
      have hh:=Nat.le_of_dvd (by decide :0<(2+1:ℕ)) hD
      have hpp:=Nat.le_self_pow hw0.ne' p
      omega
    exact hPr.odd_of_ne_two hr2
  have htNo:t≠C:=by
    intro he
    rw [he] at ht
    have hRform:R=X*P-1:=Nat.eq_of_mul_eq_mul_left hC ht
    have hpO:=hp.eq_two_or_odd.resolve_left (by omega)
    have hOddXP:Odd (X*P):=(hp.odd_of_ne_two (by omega)).pow.mul ((hp.odd_of_ne_two (by omega)).pow)
    have hOddR':R%2=1:=Nat.odd_iff.mp hOddR
    have hOddXP':(X*P)%2=1:=Nat.odd_iff.mp hOddXP
    omega
  let _ : NeZero Q := ⟨hQ.ne'⟩
  have hProdZ:(R:ZMod Q)=(-1)^k:=by
    unfold R k
    rw [Nat.cast_prod,←Finset.prod_const]
    apply Finset.prod_congr rfl
    intro r hr
    have hD:Q∣r+1:=(pow_dvd_pow p (hMin r hr)).trans (hW r hr).2.2
    have hh:((r+1:ℕ):ZMod Q)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hD
    push_cast at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hPZ:(P:ZMod Q)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hPQ
  have hMod:(t:ZMod Q)*(-1)^k+(C:ZMod Q)=0:=by
    have hh:=congrArg (fun n:ℕ=>(n:ZMod Q)) hEq
    push_cast at hh
    rw [hProdZ,hPZ,mul_zero,mul_zero] at hh
    exact hh
  have hQCap:Q≤t+C:=by
    rcases Nat.even_or_odd k with hEven|hOdd
    · rw [hEven.neg_one_pow,mul_one,←Nat.cast_add] at hMod
      exact Nat.le_of_dvd (Nat.add_pos_right _ hC) ((ZMod.natCast_eq_zero_iff _ _).mp hMod)
    · rw [hOdd.neg_one_pow,mul_neg_one] at hMod
      have he:(t:ZMod Q)=(C:ZMod Q):=by linear_combination -hMod
      have hM:Nat.ModEq Q t C:=(ZMod.natCast_eq_natCast_iff t C Q).mp he
      by_contra! hNo
      have htQ:t<Q:=(Nat.le_add_right t C).trans_lt hNo
      have hCQ:C<Q:=(Nat.le_add_left C t).trans_lt hNo
      exact htNo (by simpa [Nat.ModEq,Nat.mod_eq_of_lt htQ,Nat.mod_eq_of_lt hCQ] using hM)
  refine ⟨r0,hr0,hMin,?_⟩
  have hCX:C≤C*X:=Nat.le_mul_of_pos_right _ hX
  change Q≤(2^k+1)*C*X
  nlinarith

/-- Once the minimum credit is bounded, remove one directly
funded prime and absorb its credit into the starting length.
Induction gives a rank-uniform upper bound for every possible
total credit. No fixed-helper or fixed-period assumptions. -/
theorem total_bound {p C x:ℕ} (hp:p.Prime) (hp5:5≤p) (hC:0<C) (hx:0<x)
    (S:Finset ℕ) (w:ℕ→ℕ)
    (hW:∀r∈S,r.Prime∧0<w r∧p^(w r)∣r+1)
    (hFund:(∏r∈S,r)∣C*G p (x+∑r∈S,w r)):
    p^(∑r∈S,w r)≤cap C S.card (p^x):=by
  classical
  induction hN:S.card using Nat.strong_induction_on generalizing S x with
  | h n ih =>
    by_cases hS:S=∅
    · subst S
      have hn0:n=0:=by simpa using hN.symm
      rw [hn0]
      simp [cap]
    have hNon:S.Nonempty:=Finset.nonempty_iff_ne_empty.mpr hS
    obtain ⟨r,hr,hMin,hQ⟩:=min_credit hp hp5 hC hx S hNon w hW hFund
    let U:=S.erase r
    have hU:U⊆S:=erase_subset _ _
    have hCard:U.card+1=S.card:=by unfold U;rw [card_erase_of_mem hr];have hh:=card_pos.mpr hNon;omega
    have hSum:w r+∑s∈U,w s=∑s∈S,w s:=by rw [←insert_erase hr,sum_insert (notMem_erase _ _)]
    have hPay:(∏s∈U,s)∣C*G p ((x+w r)+∑s∈U,w s):=by
      rw [add_assoc,hSum]
      exact (Finset.prod_dvd_prod_of_subset U S id hU).trans hFund
    have hTh:=ih U.card (by omega) (x:=x+w r) (S:=U) (by omega) (fun s hs=>hW s (hU hs)) hPay (by rfl)
    let X:=p^x
    let T:=(2^(U.card+1)+1)*C*X
    have hQ':p^(w r)≤T:=by simpa [T,X,hCard] using hQ
    have hX:p^(x+w r)≤X*T:=by rw [pow_add];exact Nat.mul_le_mul_left _ hQ' 
    have hCap:=cap_mono C U.card _ _ hX
    rw [←hSum,pow_add,show n=U.card+1 by omega]
    change p^(w r)*p^(∑s∈U,w s)≤T*cap C U.card (X*T)
    exact Nat.mul_le_mul hQ' (hTh.trans hCap)

/-- Zero-credit roots are irrelevant for a direct paid bank; strip
them without changing the shifted length or the total credit. -/
theorem total_bound_strip_zero {p C x:ℕ} (hp:p.Prime) (hp5:5≤p) (hC:0<C) (hx:0<x)
    (S:Finset ℕ) (w:ℕ→ℕ)
    (hW:∀r∈S,r.Prime∧p^(w r)∣r+1)
    (hFund:(∏r∈S,r)∣C*G p (x+∑r∈S,w r)):
    p^(∑r∈S,w r)≤cap C (S.filter (fun r=>0<w r)).card (p^x):=by
  classical
  let T:=S.filter (fun r=>0<w r)
  have hSub:T⊆S:=filter_subset _ _
  have hSum:∑r∈T,w r=∑r∈S,w r:=by
    unfold T
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases h:0<w r
    · simp [h]
    · have h0:w r=0:=by omega
      simp [h0]
  have hTW:∀r∈T,r.Prime∧0<w r∧p^(w r)∣r+1:=by
    intro r hr
    exact ⟨(hW r (hSub hr)).1,(Finset.mem_filter.mp hr).2,(hW r (hSub hr)).2⟩
  have hPay:(∏r∈T,r)∣C*G p (x+∑r∈T,w r):=by
    rw [hSum]
    exact (Finset.prod_dvd_prod_of_subset T S id hSub).trans hFund
  have h:=total_bound hp hp5 hC hx T w hTW hPay
  rwa [hSum] at h

#print axioms total_bound_strip_zero
#print axioms min_credit
#print axioms total_bound
end DirectSquarefreeRankBudget
