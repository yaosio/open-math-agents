import RevisitPerfectSwap
namespace RevisitParityCatalyst
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 12000000

theorem scale_six_edge {m Z M W:ℕ} (h:Edge m Z M W) (hC:M.Coprime 6):
    Edge (m*6) (2*Z) (M*6) (2*W):=by
  obtain ⟨p,e,d,R,hp,hd,hR,hCP,hm,hM,hDiv,hPay,hEq⟩:=h
  have hD:p∣M:=(dvd_pow_self _ hd.ne').trans (hM ▸ dvd_mul_left _ _)
  have h6:p.Coprime 6:=hC.of_dvd_left hD
  refine ⟨p,e,d,R*6,hp,hd,Nat.mul_pos hR (by decide),hCP.mul_right h6,?_,?_,hDiv,
    hPay.trans (dvd_mul_left _ _),?_⟩
  · rw [hm];ring
  · rw [hM];ring
  · calc
      _=2*(Z*G p (e+d+1)):=by ring
      _=2*(W*p^d*G p (e+1)):=by rw [hEq]
      _=_:=by ring

theorem has_neighbor {n M W:ℕ} (h:Reach n M W) (hne:M≠1):
    ∃m Z:ℕ,Reach n m Z∧(Edge m Z M W∨Edge M W m Z):=by
  cases h with
  | start=>exact False.elim (hne rfl)
  | up h he=>exact ⟨_,_,h,Or.inl he⟩
  | down h he=>exact ⟨_,_,h,Or.inr he⟩

theorem square_v {M p:ℕ} (hM:0<M) (hSq:∃K:ℕ,M=K^2):
    Even (v p M):=by
  obtain ⟨K,hK⟩:=hSq
  have hK0:0<K:=by
    by_contra! h
    have he:K=0:=by omega
    rw [he] at hK
    omega
  rw [hK,pow_two,v_mul hK0 hK0]
  exact ⟨v p K,rfl⟩

theorem row_parity_low {p e d Z W:ℕ} (hp:Odd p) (he:Even e)
    (hD:d∣e+1) (hEq:Z*G p (e+d+1)=W*p^d*G p (e+1)):
    2∣W:=by
  have hp2:=Nat.odd_iff.mp hp
  have he2:=Nat.even_iff.mp he
  have hd2:d%2=1:=by
    by_contra! hh
    have h0:d%2=0:=by omega
    have hd:2∣d:=Nat.dvd_iff_mod_eq_zero.mpr h0
    have he':2∣e+1:=hd.trans hD
    omega
  have h2New:2∣G p (e+d+1):=Nat.dvd_iff_mod_eq_zero.mpr (by rw [G_mod_one (by decide) hp2];omega)
  have h2Old:¬2∣G p (e+1):=by
    intro h
    have hh:=Nat.mod_eq_zero_of_dvd h
    rw [G_mod_one (by decide) hp2] at hh
    omega
  have hPow:¬2∣p^d:=by have hh:=Nat.odd_iff.mp (hp.pow (n:=d));omega
  have hDiv:2∣Z*G p (e+d+1):=dvd_mul_of_dvd_right h2New _
  rw [hEq] at hDiv
  exact (Nat.prime_two.dvd_mul.mp ((Nat.prime_two.dvd_mul.mp hDiv).resolve_right h2Old)).resolve_right hPow

theorem row_parity_high {p e d Z W:ℕ} (hp:Odd p) (he:Even (e+d))
    (hD:d∣e+1) (hEq:Z*G p (e+d+1)=W*p^d*G p (e+1)):
    2∣Z:=by
  have hp2:=Nat.odd_iff.mp hp
  have he2:=Nat.even_iff.mp he
  have hDF:d∣e+d+1:=by simpa [add_assoc,add_comm d 1] using Nat.dvd_add hD (dvd_refl d)
  have hd2:d%2=1:=by
    by_contra! hh
    have hd:2∣d:=Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have he':2∣e+d+1:=hd.trans hDF
    omega
  have h2Old:2∣G p (e+1):=Nat.dvd_iff_mod_eq_zero.mpr (by rw [G_mod_one (by decide) hp2];omega)
  have h2New:¬2∣G p (e+d+1):=by
    intro h
    have hh:=Nat.mod_eq_zero_of_dvd h
    rw [G_mod_one (by decide) hp2] at hh
    omega
  have hDiv:2∣W*p^d*G p (e+1):=dvd_mul_of_dvd_right h2Old _
  rw [←hEq] at hDiv
  exact (Nat.prime_two.dvd_mul.mp hDiv).resolve_right h2New

/-- An odd square witness avoiding three cannot be a maximum
one-defect state if it has any neighbor avoiding six. A
canonical move changes parity of its row length and produces
even stock. Insert perfect six at the neighbor and traverse
the scaled inverse edge to double the original stock. -/
theorem no_coprime_six_core {n M W p t:ℕ} (hn:0<n) (h:Reach n M W)
    (ht:t.Prime) (ht5:5≤t) (htN:t∣n) (hT:v t W=0)
    (hnOdd:Odd n) (hC:M.Coprime 6)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W):False:=by
  have hStock:∀ r : ℕ, r.Prime → r∣W → r∣M:=(RevisitSixBarrier.closed_if_no_six hn h ht ht5 hT hC hMax).1
  have hSquare:∃K:ℕ,M=K^2:=(RevisitSixBarrier.closed_square_if_no_six hn h ht ht5 hT hC hnOdd hMax).1
  obtain ⟨hM,hW,hEq,_,_⟩:=invariant hn h
  have hM1:M≠1:=by
    intro he
    have htD:t∣n*sig M:=dvd_mul_of_dvd_left htN _
    rw [hEq,he,one_mul] at htD
    have hh:=ht.factorization_pos_of_dvd hW.ne' htD
    change 0<v t W at hh
    omega
  obtain ⟨N,V,hN,hEdge⟩:=has_neighbor h hM1
  have hNV:0<N:=(invariant hn hN).1
  have h2clear:v t (2*W)=0:=by
    have h0:v t 2=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    rw [v_mul (by decide:0<(2:ℕ)) hW,h0,hT,zero_add]
  have hNeighbor:N.Coprime 6∧2∣V∧
      (Edge (N*6) (2*V) (M*6) (2*W)∨Edge (M*6) (2*W) (N*6) (2*V)):=by
    rcases hEdge with hIn|hOut
    · have hScaled:=scale_six_edge hIn hC
      obtain ⟨r,e,d,R,hr,hd,hR,hRC,hForm,hMform,hDiv,hPay,hLedger⟩:=hIn
      have hND:N∣M:=hMform ▸ dvd_mul_right _ _
      have hNC:N.Coprime 6:=hC.of_dvd_left hND
      have hrD:r∣M:=(dvd_pow_self _ hd.ne').trans (hMform ▸ dvd_mul_left _ _)
      have hrC:r.Coprime 6:=hC.of_dvd_left hrD
      have hr2:r≠2:=by
        intro he
        subst r
        exact (Nat.prime_two.coprime_iff_not_dvd.mp hrC) (by decide)
      have hrOdd:=hr.odd_of_ne_two hr2
      have hVR:v r R=0:=factorization_coprime_zero hr hRC
      have hVF:M=r^(e+d)*R:=by rw [hMform,hForm,pow_add];ring
      have hV:v r M=e+d:=by rw [hVF,v_mul (pow_pos hr.pos _) hR,v_qpow hr,hVR];simp
      have hEven:=square_v (p:=r) hM hSquare
      rw [hV] at hEven
      exact ⟨hNC,row_parity_high hrOdd hEven hDiv hLedger,Or.inl hScaled⟩
    · obtain ⟨r,e,d,R,hr,hd,hR,hRC,hForm,hNform,hDiv,hPay,hLedger⟩:=hOut
      have hrD:r∣W:=(dvd_pow_self _ hd.ne').trans hPay
      have hrM:r∣M:=hStock r hr hrD
      have hrC:r.Coprime 6:=hC.of_dvd_left hrM
      have hNC:N.Coprime 6:=by rw [hNform];exact hC.mul_left (hrC.pow_left _)
      have hScaled:=scale_six_edge (show Edge M W N V from ⟨r,e,d,R,hr,hd,hR,hRC,hForm,hNform,hDiv,hPay,hLedger⟩) hNC
      have hr2:r≠2:=by
        intro he
        subst r
        exact (Nat.prime_two.coprime_iff_not_dvd.mp hrC) (by decide)
      have hrOdd:=hr.odd_of_ne_two hr2
      have hVR:v r R=0:=factorization_coprime_zero hr hRC
      have hV:v r M=e:=by rw [hForm,v_mul (pow_pos hr.pos _) hR,v_qpow hr,hVR];simp
      have hEven:=square_v (p:=r) hM hSquare
      rw [hV] at hEven
      exact ⟨hNC,row_parity_low hrOdd hEven hDiv hLedger,Or.inr hScaled⟩
  obtain ⟨hNC,hEven,hScaled⟩:=hNeighbor
  have h2C:(2:ℕ).Coprime N:=(hNC.of_dvd_right (by decide:2∣(6:ℕ))).symm
  have h3C:(3:ℕ).Coprime N:=(hNC.of_dvd_right (by decide:3∣(6:ℕ))).symm
  have hN6:=RevisitPerfectSwap.insert_perfect hn hN (a:=1) (r:=3) (by decide) (by decide) (by decide) h2C h3C (by simpa using hEven)
  have hN6':Reach n (N*6) (2*V):=by simpa [pow_one,mul_assoc] using hN6
  have hM6:Reach n (M*6) (2*W):=by
    rcases hScaled with hIn|hOut
    · exact Reach.up hN6' hIn
    · exact Reach.down hN6' hOut
  have hBound:=hMax _ _ hM6 (Or.inr h2clear)
  omega

#print axioms no_coprime_six_core
end RevisitParityCatalyst
