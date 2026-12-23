import CanonicalGateBound
namespace CanonicalPairObstruction
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 5000000

theorem small_bounds {d e j k u w:ℕ} (hd:2≤d) (he:3≤e) (hJ:j+k≤1)
    (hu:d*u≤d+w+k) (hw:e*w≤e-1+u+j):u≤2 ∧ w≤1:=by
  have hU:2*(u-1)≤w+k:=by
    by_cases hh:0<u
    · have heq:d*(u-1)+d=d*u:=by
        calc
          _=d*(u-1)+d*1:=by simp
          _=d*((u-1)+1):=(Nat.mul_add _ _ _).symm
          _=d*u:=by rw [Nat.sub_add_cancel (show 1≤u by omega)]
      have hB:=Nat.mul_le_mul_right (u-1) hd
      omega
    · simp [show u=0 by omega]
  have hW:w>0→3*(w-1)+1≤u+j:=by
    intro hh
    have heq:e*(w-1)+e=e*w:=by
      calc
        _=e*(w-1)+e*1:=by simp
        _=e*((w-1)+1):=(Nat.mul_add _ _ _).symm
        _=e*w:=by rw [Nat.sub_add_cancel (show 1≤w by omega)]
    have hB:=Nat.mul_le_mul_right (w-1) he
    omega
  clear hu hw hd he
  have hw1:w≤1:=by by_contra! h;have h':=hW (by omega :0<w);omega
  exact ⟨by omega,hw1⟩

/-- A genuinely small, bounded truth table (48 possible tuples). -/
theorem small_table : ∀ D:Bool,∀ j k w:Fin 2,∀ u:Fin 3,
    j.val+k.val≤1→
    ((w.val+k.val=0 ∧ u.val=1) ∨ (w.val+k.val=1 ∧ u.val=0) ∨
      (w.val+k.val=2 ∧ u.val=(if D then 1 else 0)))→
    ((u.val+j.val=1 ∧ w.val=1) ∨ (u.val+j.val≠1 ∧ w.val=0))→
    (j.val=1 ∧ k.val=0 ∧ ((u.val=1∧w.val=0) ∨ (u.val=0∧w.val=1))) ∨
    (j.val=0 ∧ k.val=1 ∧ ((u.val=0∧w.val=0) ∨ (D=true∧u.val=1∧w.val=1))) :=by intro D;cases D <;> decide

/-- Generic two-row fixed-point classification at the canonical small
obstruction. j,k are external target credits; total at most one. -/
theorem classify_linear {d e x y j k u w:ℕ} (hd:2≤d) (he:3≤e) (hJ:j+k≤1)
    (hx:x=e-2+u+j) (hy:y=d-1+w+k)
    (hu:d*u≤y+1) (hw:e*w≤x+1)
    (hf0:y+1=d→u=1) (hf1:y+1=d+1→u=0)
    (hf2:y+1=d+2→u=(if d=2 then 1 else 0))
    (hg0:x+1=e-1→w=0) (hg1:x+1=e→w=1)
    (hg2:x+1=e+1→w=0) (hg3:x+1=e+2→w=0):
    (j=1 ∧ k=0 ∧ ((x=e∧y=d-1) ∨ (x=e-1∧y=d))) ∨
    (j=0 ∧ k=1 ∧ ((x=e-2∧y=d) ∨ (d=2∧x=e-1∧y=d+1))) :=by
  have ⟨hu2,hw1⟩:=small_bounds hd he hJ (by omega :d*u≤d+w+k) (by omega :e*w≤e-1+u+j)
  clear hu hw
  have hF:(w+k=0 ∧ u=1) ∨ (w+k=1 ∧ u=0) ∨ (w+k=2 ∧ u=(if d=2 then 1 else 0)):=by
    by_cases h0:w+k=0
    · exact Or.inl ⟨h0,hf0 (by omega)⟩
    by_cases h1:w+k=1
    · exact Or.inr (Or.inl ⟨h1,hf1 (by omega)⟩)
    exact Or.inr (Or.inr ⟨by omega,hf2 (by omega)⟩)
  have hG:(u+j=1 ∧ w=1) ∨ (u+j≠1 ∧ w=0):=by
    by_cases h1:u+j=1
    · exact Or.inl ⟨h1,hg1 (by omega)⟩
    refine Or.inr ⟨h1,?_⟩
    by_cases h0:u+j=0
    · exact hg0 (by omega)
    by_cases h2:u+j=2
    · exact hg2 (by omega)
    exact hg3 (by omega)
  clear hf0 hf1 hf2 hg0 hg1 hg2 hg3
  let J:Fin 2:=⟨j,by omega⟩
  let K:Fin 2:=⟨k,by omega⟩
  let W:Fin 2:=⟨w,by omega⟩
  let U:Fin 3:=⟨u,by omega⟩
  have hf:(w+k=0 ∧ u=1) ∨ (w+k=1 ∧ u=0) ∨ (w+k=2 ∧ u=(if decide (d=2) then 1 else 0)):=by
    simpa using hF
  have h:=small_table (decide (d=2)) J K W U hJ hf hG
  change (j=1 ∧ k=0 ∧ ((u=1∧w=0) ∨ (u=0∧w=1))) ∨
    (j=0 ∧ k=1 ∧ ((u=0∧w=0) ∨ (decide (d=2)=true∧u=1∧w=1))) at h
  rw [decide_eq_true_eq] at h
  rcases h with ⟨hj,hk,hh⟩|⟨hj,hk,hh⟩
  · rcases hh with ⟨hu,hw⟩|⟨hu,hw⟩
    · exact Or.inl ⟨hj,hk,Or.inl ⟨by omega,by omega⟩⟩
    · exact Or.inl ⟨hj,hk,Or.inr ⟨by omega,by omega⟩⟩
  · rcases hh with ⟨hu,hw⟩|⟨hD,hu,hw⟩
    · exact Or.inr ⟨hj,hk,Or.inl ⟨by omega,by omega⟩⟩
    · exact Or.inr ⟨hj,hk,Or.inr ⟨hD,by omega,by omega⟩⟩
#print axioms classify_linear
end CanonicalPairObstruction
