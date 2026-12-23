import CanonicalGateBound
namespace PairGateContraction
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 5000000

theorem geom_lt {p:ℕ} (hp:2≤p) (L:ℕ):G p L<p^L:=by
  induction L with
  | zero=>simp [G]
  | succ L ih=>
    rw [Gsucc,pow_succ]
    calc
      _<p^L+p^L:=Nat.add_lt_add_right ih _
      _=p^L*2:=by ring
      _≤_:=Nat.mul_le_mul_left _ hp

/-- Base cross-credit product is strictly smaller than the length-gate
product. This uses only the geometric size bounds; no assumptions on
Wieferich behavior or multiplicative order distribution. -/
theorem gate_product_strict {p q d e:ℕ} (hp:p.Prime) (hq:q.Prime) (hd:0<d) (he:0<e)
    (_hA:0<v p (G q d)) (hB:0<v q (G p e)):
    v p (G q d)*v q (G p e)<d*e:=by
  let a:=v p (G q d)
  let b:=v q (G p e)
  have ha:p^a<q^d:=(Nat.le_of_dvd (Gpos _ _ hd) ((hp.pow_dvd_iff_le_factorization (Gpos _ _ hd).ne').mpr le_rfl)).trans_lt (geom_lt hq.two_le d)
  have hb:q^b<p^e:=(Nat.le_of_dvd (Gpos _ _ he) ((hq.pow_dvd_iff_le_factorization (Gpos _ _ he).ne').mpr le_rfl)).trans_lt (geom_lt hp.two_le e)
  have h1:p^(a*b)<q^(d*b):=by rw [pow_mul,pow_mul];exact Nat.pow_lt_pow_left ha hB.ne'
  have h2:q^(d*b)<p^(d*e):=by rw [mul_comm d b,mul_comm d e,pow_mul,pow_mul];exact Nat.pow_lt_pow_left hb hd.ne'
  change a*b<d*e
  by_contra! hn
  exact (not_lt_of_ge (Nat.pow_le_pow_right hp.pos hn)) (h1.trans h2)

/-- A base charge c>0 at return gate d gives a global linear upper
bound on the row credit, not just a logarithmic approximation. -/
theorem general_gate_linear {p q d L c:ℕ} (hp:p.Prime) (hp2:p≠2) (hq:1<q)
    (hd:0<d) (hL:0<L) (hc:0<c) (hGate:∀l,p∣G q l↔d∣l) (hC:v p (G q d)=c):
    d*v p (G q L)≤c*L:=by
  by_cases h:d∣L
  · obtain ⟨k,hk⟩:=h
    have hk0:0<k:=by by_contra! hn;rw [show k=0 by omega,mul_zero] at hk;omega
    have hCarry:=UniformOddTowerSize.carry_active hp hp2 hq hd hL ((hGate d).mpr (dvd_refl _)) ⟨k,hk⟩
    rw [hC,hk,Nat.mul_div_cancel_left k hd] at hCarry
    rw [hk,hCarry]
    have hV:=CanonicalGateBound.val_succ_le hp hk0
    have hK:v p k≤k-1:=by omega
    have hM:k-1≤c*(k-1):=Nat.le_mul_of_pos_left _ hc
    have hE:c*(k-1)+c=c*k:=by calc
      _=c*(k-1)+c*1:=by simp
      _=c*((k-1)+1):=(Nat.mul_add _ _ _).symm
      _=c*k:=by rw [Nat.sub_add_cancel (show 1≤k by omega)]
    have hB:c+v p k≤c*k:=by omega
    calc
      _≤d*(c*k):=Nat.mul_le_mul_left _ hB
      _=c*(d*k):=by ring
  · have hz:v p (G q L)=0:=Nat.factorization_eq_zero_of_not_dvd (fun h' => h ((hGate L).mp h'))
    rw [hz,mul_zero];omega

/-- Eliminating the coupled linear inequalities gives explicit
row-length bounds for arbitrary odd-prime pairs once the auxiliary
target credits j,k are bounded. -/
theorem pair_cap {p q d e a b x y j k c f:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hp2:p≠2) (hq2:q≠2) (hd:0<d) (he:0<e) (hc:0<c) (hf:0<f)
    (hBack:∀l,p∣G q l↔d∣l) (hFor:∀l,q∣G p l↔e∣l)
    (hC:v p (G q d)=c) (hF:v q (G p e)=f)
    (hx:x=a+v p (G q (y+1))+j) (hy:y=b+v q (G p (x+1))+k):
    c*f<d*e ∧
    (d*e-c*f)*x≤d*e*(a+j)+c*e*(b+k+1)+c*f ∧
    (d*e-c*f)*y≤d*e*(b+k)+f*d*(a+j+1)+c*f:=by
  have hStrict:=gate_product_strict hp hq hd he (by simpa [hC] using hc) (by simpa [hF] using hf)
  rw [hC,hF] at hStrict
  have h1:=general_gate_linear hp hp2 hq.one_lt hd (Nat.succ_pos y) hc hBack hC
  have h2:=general_gate_linear hq hq2 hp.one_lt he (Nat.succ_pos x) hf hFor hF
  have hX:d*x≤d*(a+j)+c*(y+1):=by
    calc
      _=d*(a+j)+d*v p (G q (y+1)):=by rw [hx];ring
      _≤_:=Nat.add_le_add_left h1 _
  have hY:e*y≤e*(b+k)+f*(x+1):=by
    calc
      _=e*(b+k)+e*v q (G p (x+1)):=by rw [hy];ring
      _≤_:=Nat.add_le_add_left h2 _
  refine ⟨hStrict,?_ ,?_⟩
  · have hBig:d*e*x≤d*e*(a+j)+c*e*(b+k+1)+c*f+(c*f)*x:=by
      calc
        _=(d*x)*e:=by ring
        _≤(d*(a+j)+c*(y+1))*e:=Nat.mul_le_mul_right e hX
        _=d*e*(a+j)+c*e+c*(e*y):=by ring
        _≤d*e*(a+j)+c*e+c*(e*(b+k)+f*(x+1)):=Nat.add_le_add_left (Nat.mul_le_mul_left c hY) _
        _=_:=by ring
    have hE:(d*e-c*f)*x+(c*f)*x=d*e*x:=by rw [←Nat.add_mul,Nat.sub_add_cancel hStrict.le]
    omega
  · have hBig:d*e*y≤d*e*(b+k)+f*d*(a+j+1)+c*f+(c*f)*y:=by
      calc
        _=(e*y)*d:=by ring
        _≤(e*(b+k)+f*(x+1))*d:=Nat.mul_le_mul_right d hY
        _=d*e*(b+k)+f*d+f*(d*x):=by ring
        _≤d*e*(b+k)+f*d+f*(d*(a+j)+c*(y+1)):=Nat.add_le_add_left (Nat.mul_le_mul_left f hX) _
        _=_:=by ring
    have hE:(d*e-c*f)*y+(c*f)*y=d*e*y:=by rw [←Nat.add_mul,Nat.sub_add_cancel hStrict.le]
    omega
#print axioms gate_product_strict
#print axioms pair_cap
end PairGateContraction
