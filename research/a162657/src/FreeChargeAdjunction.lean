import TwoWitnessAdjunction
namespace FreeChargeAdjunction
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 6000000

/-- A fully self-funded prime-index block disjoint from the old witness
and the new prime changes no old denominator, but gives controllable
credit on the new prime. Its prime index need not divide the block. -/
theorem free_credit {m H p j:ℕ} (hp:p.Prime) (hm:0<m) (hH:0<H)
    (hmp:m.Coprime p) (hHp:H.Coprime p) (hmH:m.Coprime H)
    (hSig:sig H=p^j*H):
    Den (m*H)=Den m ∧ v p (sig (m*H))=v p (sig m)+j:=by
  have hMH:0<m*H:=Nat.mul_pos hm hH
  have hP:0<p^j:=pow_pos hp.pos _
  have h0:v p m=0:=factorization_coprime_zero hp hmp.symm
  have h1:v p H=0:=factorization_coprime_zero hp hHp.symm
  constructor
  · apply Nat.eq_of_factorization_eq (den_pos hMH).ne' (den_pos hm).ne'
    intro r
    change v r (Den (m*H))=v r (Den m)
    rw [den_v hMH (sig_pos hMH),sigmul hmH,v_mul hm hH,v_mul (sig_pos hm) (sig_pos hH),hSig,
      v_mul hP hH,v_qpow hp,den_v hm (sig_pos hm)]
    by_cases hr:r=p
    · subst r
      simp [h0,h1]
    · simp only [hr,if_false,zero_add];omega
  · rw [sigmul hmH,v_mul (sig_pos hm) (sig_pos hH),hSig,v_mul hP hH,v_qpow hp]
    simp [h1]

theorem all_powers {m H p j d:ℕ} (hp:p.Prime) (hm:0<m) (hH:0<H)
    (hmp:m.Coprime p) (hHp:H.Coprime p) (hmH:m.Coprime H)
    (hSig:sig H=p^j*H) (hGap:¬d∣j)
    (hQuiet:∀l,¬d∣l→∀r,0<v r (Den m)→v r (G p l)=0):
    ∀b:ℕ,∃M:ℕ,0<M∧Den M=Den m*p^b:=by
  obtain ⟨hD,hV⟩:=free_credit hp hm hH hmp hHp hmH hSig
  apply TwoWitnessAdjunction.all_powers hp hm (Nat.mul_pos hm hH) hmp
    (Nat.coprime_mul_iff_left.mpr ⟨hmp,hHp⟩) rfl hD
  · rw [hV];omega
  · rw [hV,Nat.add_sub_cancel_left]
    exact hGap
  · exact hQuiet

/-- Explicit exact three-free triperfect number: disproves the guess
that all known integer-abundancy blocks share primes with their index. -/
def H3:ℕ:=2^8*5*7*19*37*73

theorem H3_credit:sig H3=3*H3:=by
  unfold H3
  rw [sigmul (by decide : (2^8*5*7*19*37:ℕ).Coprime 73),
    sigmul (by decide : (2^8*5*7*19:ℕ).Coprime 37),
    sigmul (by decide : (2^8*5*7:ℕ).Coprime 19),
    sigmul (by decide : (2^8*5:ℕ).Coprime 7),
    sigmul (by decide : (2^8:ℕ).Coprime 5),
    gpow Nat.prime_two,sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),sigprime (by decide : (19:ℕ).Prime),
    sigprime (by decide : (37:ℕ).Prime),sigprime (by decide : (73:ℕ).Prime)]
  decide

theorem H3_coprime:H3.Coprime 3:=by decide

theorem three_adjoin {m d:ℕ} (hm:0<m) (hmp:m.Coprime 3) (hmH:m.Coprime H3)
    (hd:2≤d) (hQuiet:∀l,¬d∣l→∀r,0<v r (Den m)→v r (G 3 l)=0):
    ∀b:ℕ,∃M:ℕ,0<M∧Den M=Den m*3^b:=by
  apply all_powers (j:=1) (by decide : (3:ℕ).Prime) hm (by decide :0<H3) hmp H3_coprime hmH
  · simpa using H3_credit
  · exact Nat.not_dvd_of_pos_of_lt (by decide :0<(1:ℕ)) (by omega :1<d)
  · exact hQuiet

#print axioms free_credit
#print axioms all_powers
#print axioms H3_credit
#print axioms three_adjoin
end FreeChargeAdjunction
