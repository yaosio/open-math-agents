import UniformLowDyadicStrip
namespace UniformTwoParityLayers
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000

theorem binary_fermat {p:ℕ} (hp:p.Prime) (hp3:3≤p):p∣G 2 (p-1):=by
  have hD:=natural_fermat hp (by decide :0<2)
    (fun h=>(not_le_of_gt (by omega :2<p)) (Nat.le_of_dvd (by decide :0<2) h))
  have hEq:=G_sub_one 2 (p-1) (by decide)
  simp only [Nat.reduceSubDiff,one_mul] at hEq
  simpa [hEq] using hD

/-- Two adjacent source shifts cover both parities with a threshold
lcm(p−1,q−1)*p*q in the odd-prime-factor count. This is an explicit
smaller budget than the former generic arbitrary-rank construction.
No cutoff in a or b. -/
theorem both_parities {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p) (hq4:q%4=3):
    let L:=(p-1).lcm (q-1)
    ∀b:ℕ,0<b→∃T:ℕ,(T=L∨T=L*q)∧Even (b+v q (G 2 T)+1)∧
      (T*p≤UniformOddLayerCount.oddOmega (b+v q (G 2 T)+1)→
       ∀a:ℕ,0<a→∃m:ℕ,0<m∧Den m=p^a*q^b):=by
  let L:=(p-1).lcm (q-1)
  have hL:0<L:=Nat.lcm_pos (by omega) (by omega)
  have hpL:p∣G 2 L:=by
    obtain ⟨k,hk⟩:=(Nat.dvd_lcm_left (p-1) (q-1))
    change L=(p-1)*k at hk
    rw [hk]
    exact period_funding (binary_fermat hp hp3)
  have hqL:q∣G 2 L:=by
    obtain ⟨k,hk⟩:=(Nat.dvd_lcm_right (p-1) (q-1))
    change L=(q-1)*k at hk
    rw [hk]
    exact period_funding (binary_fermat hq (by omega))
  have hqstep:=UniversalBinaryShift.p_step hq (by omega) hL hqL
  change ∀b:ℕ,0<b→∃T:ℕ,(T=L∨T=L*q)∧Even (b+v q (G 2 T)+1)∧_
  intro b hb
  have hChoice:∃T:ℕ,(T=L∨T=L*q)∧Even (b+v q (G 2 T)+1):=by
    by_cases h:Even (b+v q (G 2 L)+1)
    · exact ⟨L,Or.inl rfl,h⟩
    · refine ⟨L*q,Or.inr rfl,?_⟩
      rw [hqstep,Nat.even_iff]
      rw [Nat.even_iff] at h
      omega
  obtain ⟨T,hT,hEven⟩:=hChoice
  have hT0:0<T:=by rcases hT with rfl|rfl;exact hL;exact Nat.mul_pos hL hq.pos
  have hpT:p∣G 2 T:=by rcases hT with rfl|rfl;exact hpL;exact period_funding hpL
  have hqT:q∣G 2 T:=by rcases hT with rfl|rfl;exact hqL;exact period_funding hqL
  have hpstep:=UniversalBinaryShift.p_step hp hp3 hT0 hpT
  have hqstep' :=UniversalBinaryShift.q_step hp hq hpq hp3 hT0 hqT
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  refine ⟨T,hT,hEven,?_⟩
  intro hCount a ha
  let B:=b+v q (G 2 T)+1
  let I:=UniformOddLayerCount.layers B
  change T*p≤UniformOddLayerCount.oddOmega B at hCount
  have hB:0<B:=by unfold B;omega
  have hCard:T*p-1+1≤I.card:=by
    unfold I
    rw [UniformOddLayerCount.layers_card]
    have hh:=Nat.mul_pos hT0 hp.pos
    omega
  obtain ⟨R,hR,hRC,hR2,hPay,hQuiet,hRes⟩:=GeneralNeutralReserve.reserve hp hq hq4 hB I hCard
    (UniformOddLayerCount.layers_spec hB hEven)
  exact UniformNeutralShift.close hp hq hpq hp3 ha hb hg hGate hT0 hpstep hqstep' hR hRC hR2 hPay hQuiet hRes
#print axioms both_parities
end UniformTwoParityLayers
