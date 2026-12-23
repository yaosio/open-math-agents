import CanonicalPairWitness
namespace GeneralCanonicalCore
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 8000000

theorem double_val {p n:ℕ} (hp:p.Prime) (h3:3≤p) (hn:0<n):
    2*v p n+1≤n:=by
  have hPow:p^v p n≤n:=Nat.le_of_dvd hn ((hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)
  have hLin:∀ k:ℕ,2*k+1≤p^k:=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [pow_succ]
      have h:=Nat.mul_le_mul ih h3
      omega
  exact (hLin _).trans hPow

/-- If a geometric carry exceeds its base charge, it necessarily
uses at least twice the extra charge in the gate multiplier. -/
theorem row_extra {p s d L c:ℕ} (hp:p.Prime) (h3:3≤p) (hs:1<s)
    (hd:0<d) (hL:0<L) (hGate:∀l,p∣G s l↔d∣l) (hC:v p (G s d)=c)
    (hExtra:c<v p (G s L)):
    d*(2*(v p (G s L)-c)+1)≤L:=by
  have hAct:d∣L:=by
    by_contra h
    have hz:v p (G s L)=0:=Nat.factorization_eq_zero_of_not_dvd (fun hh=>h ((hGate _).mp hh))
    omega
  obtain ⟨k,hk⟩:=hAct
  have hk0:0<k:=by by_contra h;rw [show k=0 by omega,mul_zero] at hk;omega
  have hCarry:=UniformOddTowerSize.carry_active hp (by omega) hs hd hL ((hGate d).mpr (dvd_refl _)) ⟨k,hk⟩
  rw [hC,hk,Nat.mul_div_cancel_left k hd] at hCarry
  rw [hk,hCarry,Nat.add_sub_cancel_left]
  exact Nat.mul_le_mul_left d (double_val hp h3 hk0)

theorem abstract_cap {c f d e u w j k:ℕ} (hd:2≤d) (he:2≤e)
    (hJ:j≤e) (hK:f+k≤d)
    (hU:c<u→d*(2*(u-c))≤w+k)
    (hW:f<w→e*(2*(w-f))≤u+j-c):
    u≤c ∧ w≤f:=by
  have h1:c<u→f<w:=by
    intro hu
    have h:=hU hu
    have h2:=Nat.mul_le_mul_left d (show 2≤2*(u-c) by omega)
    omega
  have h2:f<w→c<u:=by
    intro hw
    have h:=hW hw
    have h3:=Nat.mul_le_mul_left e (show 2≤2*(w-f) by omega)
    omega
  by_contra! hn
  have hu:c<u:=by omega
  have hw:f<w:=h1 hu
  let U:=u-c
  let W:=w-f
  have hU1:0<U:=by unfold U;omega
  have hW1:0<W:=by unfold W;omega
  have hA:d*(2*U)≤d+W:=by have h:=hU hu;unfold U W;omega
  have hB:e*(2*W)≤U+e:=by have h:=hW hw;unfold U W;omega
  have hD:d≤d*U:=Nat.le_mul_of_pos_right _ hU1
  have hDU:2*U≤d*U:=Nat.mul_le_mul_right U hd
  have hE:e≤e*W:=Nat.le_mul_of_pos_right _ hW1
  have hEW:2*W≤e*W:=Nat.mul_le_mul_right W he
  rw [show e*(2*W)=e*W+e*W by ring] at hB
  rw [show d*(2*U)=d*U+d*U by ring] at hA
  omega

theorem row_is_base {p s d L c:ℕ} (hp:p.Prime) (h3:3≤p) (hs:1<s)
    (hd:0<d) (hL:0<L) (hGate:∀l,p∣G s l↔d∣l) (hC:v p (G s d)=c)
    (hCap:v p (G s L)≤c) (hc:0<c):
    (v p (G s L)=0 ∨ v p (G s L)=c) ∧ (v p (G s L)=c↔d∣L):=by
  by_cases h:d∣L
  · have hh:=UniformOddTowerSize.carry_active hp (by omega) hs hd hL ((hGate d).mpr (dvd_refl _)) h
    rw [hC] at hh
    have heq:v p (G s L)=c:=by omega
    simp [heq,h]
  · have hz:v p (G s L)=0:=Nat.factorization_eq_zero_of_not_dvd (fun hh=>h ((hGate _).mp hh))
    simp [hz,h,Ne.symm hc.ne']

/-- The general canonical hard target has only the zero or base
intrinsic carry at each row under the full bounded auxiliary rectangle j≤e, f+k≤d.
No assumption that either base carry is one is needed. -/
theorem base_only {p q d e c f u w x y j k:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hp3:3≤p) (hq3:3≤q) (hd:2≤d) (he:2≤e)
    (hc:0<c) (hce:c+1<e) (hf:0<f) (hJ:j≤e) (hK:f+k≤d)
    (hBack:∀l,p∣G q l↔d∣l) (hFor:∀l,q∣G p l↔e∣l)
    (hC:v p (G q d)=c) (hF:v q (G p e)=f)
    (hu:u=v p (G q (y+1))) (hw:w=v q (G p (x+1)))
    (hx:x=e-c-1+u+j) (hy:y=d-1+w+k):
    (u=0∨u=c) ∧ (w=0∨w=f) ∧ (u=c↔d∣w+k) ∧ (w=f↔e∣e-c+u+j):=by
  have hCap:=abstract_cap (c:=c) (f:=f) (d:=d) (e:=e) (u:=u) (w:=w) (j:=j) (k:=k) hd he hJ hK
    (fun h=>by
      have hh:=row_extra hp hp3 hq.one_lt (by omega :0<d) (by omega :0<y+1) hBack hC (by omega)
      rw [←hu,mul_add,mul_one] at hh
      omega)
    (fun h=>by
      have hh:=row_extra hq hq3 hp.one_lt (by omega :0<e) (by omega :0<x+1) hFor hF (by omega)
      rw [←hw,mul_add,mul_one] at hh
      omega)
  obtain ⟨hU,hGateU⟩:=row_is_base hp hp3 hq.one_lt (by omega :0<d) (by omega :0<y+1) hBack hC (by omega) hc
  obtain ⟨hW,hGateW⟩:=row_is_base hq hq3 hp.one_lt (by omega :0<e) (by omega :0<x+1) hFor hF (by omega) hf
  rw [←hu] at hU hGateU
  rw [←hw] at hW hGateW
  have hY:y+1=d+(w+k):=by omega
  have hX:x+1=e-c+u+j:=by omega
  change (u=c↔d∣y+1) at hGateU
  rw [hY,Nat.dvd_add_self_left] at hGateU
  change (w=f↔e∣x+1) at hGateW
  rw [hX] at hGateW
  exact ⟨hU,hW,hGateU,hGateW⟩
#print axioms double_val
#print axioms abstract_cap
#print axioms base_only
end GeneralCanonicalCore
