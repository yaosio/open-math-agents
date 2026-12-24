import RevisitRankNeutral
namespace RevisitFixedpointBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 10000000

/-- A simple linear upper bound for a p-adic valuation,
sufficient for an unconditional finite fixed-point box. -/
theorem twice_valuation_le {r L:ℕ} (hr:r.Prime) (hL:0<L):
    2*v r L≤L:=by
  have hPow:r^(v r L)∣L:=(hr.pow_dvd_iff_le_factorization hL.ne').mpr le_rfl
  have hLe:=Nat.le_of_dvd hL hPow
  have h2:2≤r:=hr.two_le
  have hAux:∀k:ℕ,2*k≤2^k:=by
    intro k
    induction k with
    | zero=>decide
    | succ k ih=>
      rw [pow_succ]
      by_cases hk:k=0
      · subst k;decide
      · omega
  exact (hAux _).trans ((Nat.pow_le_pow_left h2 _).trans hLe)

theorem twice_credit_le {p r d L:ℕ} (hr:r.Prime) (hL:0<L) (hd:2≤d)
    (hGate:∀l:ℕ,r∣G p l↔d∣l)
    (hCarry:∀l:ℕ,0<l→d∣l→v r (G p l)=v r (G p d)+v r (l/d)):
    2*v r (G p L)≤2*v r (G p d)+L:=by
  by_cases hActive:d∣L
  · have hPos:0<L/d:=Nat.div_pos (Nat.le_of_dvd hL hActive) (by omega)
    have hLe:=twice_valuation_le hr hPos
    have hDivLe:L/d≤L:=Nat.div_le_self _ _
    rw [hCarry L hL hActive]
    omega
  · have h0:v r (G p L)=0:=Nat.factorization_eq_zero_of_not_dvd (fun hh=>hActive ((hGate L).mp hh))
    rw [h0]
    omega

/-- A target-only fixed point must lie in a finite rectangle
with an explicit bound linear in target exponents and base
LTE carries, uniformly in the primes. No arbitrary search
limit or assumption about being below a p-adic jump. -/
theorem fixedpoint_bound {p q a b x y d e:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hd:2≤d) (he:2≤e)
    (hBack:∀l:ℕ,p∣G q l↔d∣l) (hFor:∀l:ℕ,q∣G p l↔e∣l)
    (hCarryP:∀l:ℕ,0<l→d∣l→v p (G q l)=v p (G q d)+v p (l/d))
    (hCarryQ:∀l:ℕ,0<l→e∣l→v q (G p l)=v q (G p e)+v q (l/e))
    (hx:x=a+v p (G q (y+1))) (hy:y=b+v q (G p (x+1))):
    x≤2*max (a+v p (G q d)) (b+v q (G p e))+1∧
      y≤2*max (a+v p (G q d)) (b+v q (G p e))+1:=by
  have hP:=twice_credit_le hp (by omega:0<y+1) hd hBack hCarryP
  have hQ:=twice_credit_le hq (by omega:0<x+1) he hFor hCarryQ
  have hMaxP:a+v p (G q d)≤max (a+v p (G q d)) (b+v q (G p e)):=le_max_left _ _
  have hMaxQ:b+v q (G p e)≤max (a+v p (G q d)) (b+v q (G p e)):=le_max_right _ _
  rcases le_total x y with hxy|hyx <;> omega

/-- At a mutual target-only fixed point, initial activation
of a return gate forces the opposite carry to be a positive
multiple of that gate. This necessary condition holds well
beyond the shallow first-jump box. -/
theorem mutual_gate_multiple {p q a b x y d e:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hBack:∀l:ℕ,p∣G q l↔d∣l) (hFor:∀l:ℕ,q∣G p l↔e∣l)
    (hx:x=a+v p (G q (y+1))) (hy:y=b+v q (G p (x+1)))
    (hxPos:a<x) (hyPos:b<y):
    (d∣b+1→d∣v q (G p (x+1)))∧
    (e∣a+1→e∣v p (G q (y+1))):=by
  have hP:0<v p (G q (y+1)):=by omega
  have hQ:0<v q (G p (x+1)):=by omega
  have hDL:d∣y+1:=(hBack _).mp ((hp.dvd_iff_one_le_factorization (Gpos q (y+1) (by omega)).ne').mpr (show 1≤v p (G q (y+1)) by omega))
  have hEL:e∣x+1:=(hFor _).mp ((hq.dvd_iff_one_le_factorization (Gpos p (x+1) (by omega)).ne').mpr (show 1≤v q (G p (x+1)) by omega))
  constructor
  · intro hh
    have hh' :=Nat.dvd_sub hDL hh
    rwa [show y+1-(b+1)=v q (G p (x+1)) by omega] at hh'
  · intro hh
    have hh' :=Nat.dvd_sub hEL hh
    rwa [show x+1-(a+1)=v p (G q (y+1)) by omega] at hh'

/-- Logarithmic carry bound expressed by a natural power
inequality, avoiding real logs or floating-point arithmetic. -/
theorem credit_le_powerbox {p r d L K:ℕ} (hr:r.Prime) (hL:0<L) (hd:2≤d)
    (hGate:∀l:ℕ,r∣G p l↔d∣l)
    (hCarry:∀l:ℕ,0<l→d∣l→v r (G p l)=v r (G p d)+v r (l/d))
    (hBox:L<2^(K+1)):
    v r (G p L)≤v r (G p d)+K:=by
  by_cases hActive:d∣L
  · have hPos:0<L/d:=Nat.div_pos (Nat.le_of_dvd hL hActive) (by omega)
    have hPow:r^(v r (L/d))∣L/d:=(hr.pow_dvd_iff_le_factorization hPos.ne').mpr le_rfl
    have hLe:=Nat.le_of_dvd hPos hPow
    have hK:v r (L/d)≤K:=by
      by_contra! hNo
      have h2:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show K+1≤v r (L/d) by omega)
      have hR:=Nat.pow_le_pow_left hr.two_le (v r (L/d))
      have hLe':L/d≤L:=Nat.div_le_self _ _
      omega
    rw [hCarry L hL hActive]
    omega
  · rw [show v r (G p L)=0 from Nat.factorization_eq_zero_of_not_dvd (fun hh=>hActive ((hGate L).mp hh))]
    omega

/-- After the coarse linear box, only logarithmically many
correction values need testing, even when target exponents
are astronomically large. This is an exact finite method
for all distinct prime pairs, based on LTE, not sample size. -/
theorem fixedpoint_correction_bound {p q a b x y d e K:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hd:2≤d) (he:2≤e)
    (hBack:∀l:ℕ,p∣G q l↔d∣l) (hFor:∀l:ℕ,q∣G p l↔e∣l)
    (hCarryP:∀l:ℕ,0<l→d∣l→v p (G q l)=v p (G q d)+v p (l/d))
    (hCarryQ:∀l:ℕ,0<l→e∣l→v q (G p l)=v q (G p e)+v q (l/e))
    (hx:x=a+v p (G q (y+1))) (hy:y=b+v q (G p (x+1)))
    (hK:2*max (a+v p (G q d)) (b+v q (G p e))+2<2^(K+1)):
    x-a≤v p (G q d)+K∧y-b≤v q (G p e)+K:=by
  obtain ⟨hxB,hyB⟩:=fixedpoint_bound hp hq hd he hBack hFor hCarryP hCarryQ hx hy
  have hP:=credit_le_powerbox hp (by omega:0<y+1) hd hBack hCarryP (show y+1<2^(K+1) by omega)
  have hQ:=credit_le_powerbox hq (by omega:0<x+1) he hFor hCarryQ (show x+1<2^(K+1) by omega)
  omega

#print axioms twice_valuation_le
#print axioms twice_credit_le
#print axioms fixedpoint_bound
#print axioms mutual_gate_multiple
#print axioms credit_le_powerbox
#print axioms fixedpoint_correction_bound
end RevisitFixedpointBound
