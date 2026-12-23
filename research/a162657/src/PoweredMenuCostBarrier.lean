import RankThreeDecision
import MixedPoweredPathBound
namespace PoweredMenuCostBarrier
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 5000000

/-- Acyclic fixed-source residual stock cannot support an arbitrarily
long interval of powered source-credit shifts. This applies to ANY
prime base s and ANY paid path with residual ≤2^A F². -/
theorem cost_cap {q d T p J s F Z A:ℕ} (hq:2≤q) (hs:2≤s) (hZ:0<Z)
    (hF:F≤G q d) (hRes:Z≤2^A*F^2) (hStock:s^(T*q^J*p-1)∣Z):
    T*p*q^J≤A+1+2*d*q:=by
  let M:=T*q^J*p-1
  have hPow:2^M≤s^M:=Nat.pow_le_pow_left hs _
  have hG:F≤q^d:=hF.trans (CofundedCompanionCharge.geo_cap hq).le
  have hQ:q≤2^q:=(Nat.lt_two_pow_self).le
  have hF2:F≤2^(q*d):=hG.trans (by rw [pow_mul];exact Nat.pow_le_pow_left hQ _)
  have hZ2:Z≤2^(A+2*d*q):=by
    calc
      _≤2^A*F^2:=hRes
      _≤2^A*(2^(q*d))^2:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF2 _)
      _=2^(A+2*d*q):=by
        rw [←pow_mul,←pow_add]
        congr 1
        ring
  have h2:2^M≤2^(A+2*d*q):=hPow.trans ((Nat.le_of_dvd hZ hStock).trans hZ2)
  have hM:M≤A+2*d*q:=by
    by_contra! h
    have hh:=Nat.pow_lt_pow_right (by decide :1<(2:ℕ)) h
    omega
  unfold M at hM
  have he:T*p*q^J=T*q^J*p:=by ring
  omega

/-- In particular a single powered leaf cannot cover all d source
residues by the exponential LTE menu when the stock comes from
one source period d≥2 and its preparatory bank has residual ≤256 F² (including SCC ranks ≤3). -/
theorem no_full_menu {q d T p J s F Z A:ℕ} (hq:5≤q) (hd:2≤d) (hT:2≤T) (hp:3≤p)
    (hs:2≤s) (hZ:0<Z) (hF:F≤G q d) (hRes:Z≤2^A*F^2) (hA:A≤8) (hJ:d-1≤J):
    ¬s^(T*q^J*p-1)∣Z:=by
  intro hStock
  have hCap:=cost_cap (by omega :2≤q) hs hZ hF hRes hStock
  have hD:d-1≤2^(d-2):=by
    have hh:(d-2)<2^(d-2):=Nat.lt_two_pow_self
    omega
  have hDQ:d-1≤q^(d-2):=hD.trans (Nat.pow_le_pow_left (by omega :2≤q) _)
  have hQpow:q*(d-1)≤q^(d-1):=by
    calc
      _≤q*q^(d-2):=Nat.mul_le_mul_left _ hDQ
      _=q^(d-1):=by rw [←pow_succ'];congr 1;omega
  have hPJ:q*(d-1)≤q^J:=hQpow.trans (Nat.pow_le_pow_right (by omega :0<q) hJ)
  have h6:6≤T*p:=by exact Nat.mul_le_mul hT hp
  have hLower:6*(q*(d-1))≤T*p*q^J:=Nat.mul_le_mul h6 hPJ
  have hStrict:A+1+2*d*q<6*(q*(d-1)):=by
    have hdq:2*q≤d*q:=Nat.mul_le_mul_right q hd
    have hd1:d-1+1=d:=by omega
    have heq:q*(d-1)+q=d*q:=by
      calc
        _=q*(d-1+1):=by ring
        _=d*q:=by rw [hd1,Nat.mul_comm]
    have h2dq:2*d*q=2*(d*q):=by ring
    rw [h2dq]
    omega
  exact (not_le_of_gt hStrict) (hLower.trans hCap)

/-- Same obstruction with the exact residual stock after a fully
paid distinct-prime-power path. -/
theorem no_full_menu_acyclic {q d T p J s F Z n:ℕ} {S:Finset ℕ} {B:Bool}
    (hq:5≤q) (hd:2≤d) (hT:2≤T) (hp:3≤p) (hs:2≤s)
    (hF0:0<F) (hF:F≤G q d) (hJ:d-1≤J)
    (hWalk:MixedPoweredPathBound.MixedPath F S B Z n):
    ¬s^(T*q^J*p-1)∣Z:=by
  -- The path invariant supplies exactly the 4F² residual cap.
  have hInv:=MixedPoweredPathBound.invariants hF0 hWalk
  have hBound:=MixedPoweredPathBound.finite hF0 hWalk
  exact no_full_menu (A:=2) hq hd hT hp hs hInv.1 hF (by simpa using hBound.1) (by decide) hJ

/-- Even genuine cycles of rank at most three in the preparatory
bank cannot fund the entire exponential single-leaf menu. -/
theorem no_full_menu_rank3 {q d T p J s F R Z N:ℕ}
    (hq:5≤q) (hd:2≤d) (hT:2≤T) (hp:3≤p) (hs:2≤s)
    (hF0:0<F) (hZ:0<Z) (hF:F≤G q d) (hJ:d-1≤J)
    (hWalk:CyclicBlockWalk.Walk F 3 R Z N):
    ¬s^(T*q^J*p-1)∣Z:=by
  have hB:Z≤148*F^2:=by
    simpa [CyclicRankBound.residualCap] using (CyclicRankBound.bounds hF0 (by decide :0<(3:ℕ)) hWalk).1
  exact no_full_menu (A:=8) hq hd hT hp hs hZ hF
    (hB.trans (Nat.mul_le_mul_right _ (by decide :148≤2^8))) (by decide) hJ

#print axioms cost_cap
#print axioms no_full_menu
#print axioms no_full_menu_rank3
end PoweredMenuCostBarrier
