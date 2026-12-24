import RevisitSixBarrier
namespace RevisitPerfectSwap
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 12000000

/-- Any even perfect block whose binary part is available can
be inserted in a paid reversible component by buying its
binary row and then its Mersenne-prime companion. -/
theorem insert_perfect {n M Z a r:ℕ} (hn:0<n) (h:Reach n M Z)
    (ha:0<a) (hr:r.Prime) (hR:r=G 2 (a+1))
    (h2:(2:ℕ).Coprime M) (hRC:r.Coprime M)
    (hStock:2^a∣Z):
    Reach n (M*2^a*r) (2*Z):=by
  obtain ⟨hM,hZ,_,_,_⟩:=invariant hn h
  let U:=Z/2^a
  have hU:0<U:=Nat.div_pos (Nat.le_of_dvd hZ hStock) (pow_pos (by decide) _)
  have hUZ:U*2^a=Z:=Nat.div_mul_cancel hStock
  let W:=U*r
  have hEq:Z*G 2 (0+a+1)=W*2^a*G 2 (0+1):=by
    rw [zero_add,←hR,show G 2 (0+1)=1 by decide,mul_one]
    unfold W
    calc
      _=(U*2^a)*r:=by rw [hUZ]
      _=_:=by ring
  have hPath:=RevisitMinimalDecomposition.decompose Nat.prime_two a hZ hStock hEq
  have hInitial:Reach n (2^0*M) Z:=by simpa using h
  have hReach:=RevisitOneDefectOptimum.forward_path Nat.prime_two hPath hM h2 hInitial
  have hForm:2^(0+a)*M=M*2^a:=by rw [zero_add,mul_comm]
  rw [hForm] at hReach
  have hRpower:r+1=2^(a+1):=by
    rw [hR]
    have hh:=G_sub_one 2 (a+1) (by decide)
    simp only [Nat.reduceSubDiff,one_mul] at hh
    have hP:0<(2:ℕ)^(a+1):=pow_pos (by decide) _
    omega
  have hrOdd:r≠2:=by
    intro he
    have hEven:(2:ℕ)∣2^(a+1):=dvd_pow_self _ (by omega)
    rw [←hRpower,he] at hEven
    exact (by decide:¬(2:ℕ)∣3) hEven
  have hC:r.Coprime (M*2^a):=hRC.mul_right (((Nat.coprime_primes hr Nat.prime_two).mpr hrOdd).pow_right _)
  have hFresh:=RevisitPerfectCatalyst.fresh_edge hr (Nat.mul_pos hM (pow_pos (by decide) _)) hC (show r∣W from dvd_mul_left _ _)
  have hW:W/r*(r+1)=2*Z:=by
    unfold W
    rw [Nat.mul_div_cancel _ hr.pos,hRpower,pow_succ]
    calc
      _=2*(U*2^a):=by ring
      _=2*Z:=by rw [hUZ]
  rw [hW] at hFresh
  exact Reach.up hReach hFresh

/-- An entirely unused binary numerator may be retracted,
then replaced by a funded perfect block. The new stock is
strictly larger (abundancy 2 instead of less than 2), without
restoring any odd target valuation. -/
theorem swap_binary {n M Z e R a r:ℕ} (hn:0<n) (h:Reach n M Z)
    (hR:0<R) (h2:(2:ℕ).Coprime R) (hm:M=2^e*R)
    (hFree:G 2 (e+1)∣Z) (ha:0<a) (hr:r.Prime) (hRprime:r=G 2 (a+1))
    (hRC:r.Coprime R)
    (hStock:a≤e+v 2 Z):
    ∃V:ℕ,Reach n (R*2^a*r) V∧Z<V∧
      (∀ t : ℕ, t.Prime → t≠2 → v t Z=0 → v t V=0):=by
  have hZ:0<Z:=(invariant hn h).2.1
  obtain ⟨U,hU⟩:=hFree
  have hU0:0<U:=by
    by_contra! h
    have he:U=0:=by omega
    rw [he,mul_zero] at hU
    omega
  let W:=U*2^e
  have hW:0<W:=Nat.mul_pos hU0 (pow_pos (by decide) _)
  have hPay:2^e∣W:=dvd_mul_left _ _
  have hEq:W*G 2 (0+e+1)=Z*2^e*G 2 (0+1):=by
    rw [zero_add,show G 2 (0+1)=1 by decide,mul_one,hU]
    unfold W;ring
  have hPath:=RevisitMinimalDecomposition.decompose Nat.prime_two e hW hPay hEq
  have hMform:2^(0+e)*R=M:=by rw [zero_add,hm]
  have hInitial:Reach n (2^(0+e)*R) Z:=hMform.symm ▸ h
  have hSmall:Reach n R W:=by simpa using RevisitComponentNormalization.reverse_path Nat.prime_two hPath hR h2 hInitial
  have hOwn:v 2 (G 2 (e+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd (by decide:1<(2:ℕ)) (by omega))
  have hVU:v 2 Z=v 2 U:=by rw [hU,v_mul (Gpos _ _ (by omega)) hU0,hOwn,zero_add]
  have hVW:v 2 W=v 2 U+e:=by unfold W;rw [v_mul hU0 (pow_pos (by decide) _),v_qpow Nat.prime_two];simp
  have hPayA:2^a∣W:=(Nat.prime_two.pow_dvd_iff_le_factorization hW.ne').mpr (show a≤v 2 W by omega)
  have hNew:=insert_perfect hn hSmall ha hr hRprime h2 hRC hPayA
  have hGlt:G 2 (e+1)<2^(e+1):=by
    have hh:=G_sub_one 2 (e+1) (by decide)
    simp only [Nat.reduceSubDiff,one_mul] at hh
    have hp:0<(2:ℕ)^(e+1):=pow_pos (by decide) _
    omega
  have hGrow:Z<2*W:=by
    rw [hU]
    unfold W
    have hh:=Nat.mul_lt_mul_of_pos_right hGlt hU0
    rw [pow_succ] at hh
    calc
      _<2^e*2*U:=hh
      _=2*(U*2^e):=by ring
  refine ⟨2*W,hNew,hGrow,?_⟩
  intro t ht hne hClear
  have hUVal:v t U=0:=by
    have hh:=congrArg (v t) hU
    rw [v_mul (Gpos _ _ (by omega)) hU0,hClear] at hh
    omega
  have h2V:v t 2=0:=Nat.factorization_eq_zero_of_not_dvd (by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h))
  rw [v_mul (by decide:0<(2:ℕ)) hW,h2V,zero_add]
  unfold W
  rw [v_mul hU0 (pow_pos (by decide) _),v_qpow Nat.prime_two,if_neg hne,hUVal,add_zero]

#print axioms insert_perfect
#print axioms swap_binary
end RevisitPerfectSwap
