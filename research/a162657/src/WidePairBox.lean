import GeneralShallowCore
namespace WidePairBox
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 8000000

theorem no_adjacent_gates {d t c:ℕ} (hc:0<c) (hcd:c<d):
    ¬(d∣t ∧ d∣t+c):=by
  rintro ⟨h1,h2⟩
  have h:d∣c:=by simpa using Nat.dvd_sub h2 h1
  exact Nat.not_dvd_of_pos_of_lt hc hcd h

/-- With both base carries smaller than the opposite gate, only two
residue pairs prevent any target-only ledger solution throughout the
whole first p-adic-jump box (not just the first return). -/
theorem two_bad_phases {p q a b d e c f:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (hp3:3≤p) (hq3:3≤q)
    (hd:2≤d) (he:2≤e) (hc:0<c) (hce:c<e) (hf:0<f) (hfd:f<d)
    (ha:0<a) (hb:0<b) (hA:a+1+c+2≤q*e) (hB:b+1+f+2≤p*d)
    (hBack:∀l,p∣G q l↔d∣l) (hFor:∀l,q∣G p l↔e∣l)
    (hC:v p (G q d)=c) (hF:v q (G p e)=f):
    (∃ x y:ℕ,Den (p^x*q^y)=p^a*q^b) ↔
      ¬(d∣b+1 ∧ e∣a+c+1) ∧ ¬(e∣a+1 ∧ d∣b+f+1):=by
  have hEquiv:(∃ x y:ℕ,Den (p^x*q^y)=p^a*q^b)↔
      ∃ x y:ℕ,x=a+v p (G q (y+1))+0∧y=b+v q (G p (x+1))+0:=by
    constructor
    · rintro ⟨x,y,hD⟩
      have hLedger:=CanonicalPairWitness.aux_ledger (H:=1) hp hq hpq ha hb
        (by decide) (by simp) (by simpa using hD)
      have hV (r:ℕ):v r 1=0:=by simp [v]
      simp [sig,hV] at hLedger
      exact ⟨x,y,by omega,by omega⟩
    · rintro ⟨x,y,hx,hy⟩
      exact ⟨x,y,ShallowPairBox.ledger_to_den hp hq (ne_of_lt hpq) (by omega) (by omega)⟩
  rw [hEquiv,GeneralShallowCore.four_modes (j:=0) (k:=0) hp hq hp3 hq3 hd he hc hf
    (by omega :a+1+c+0+2≤q*e) (by omega :b+1+f+0+2≤p*d) hBack hFor hC hF]
  simp only [add_zero]
  have hNo1:¬(d∣b+1 ∧ d∣b+f+1):=by
    simpa [add_assoc,add_comm f 1] using no_adjacent_gates (d:=d) (t:=b+1) hf hfd
  have hNo2:¬(e∣a+1 ∧ e∣a+c+1):=by
    simpa [add_assoc,add_comm c 1] using no_adjacent_gates (d:=e) (t:=a+1) hc hce
  tauto

/-- The entire first-jump box is solvable with target rows alone whenever
 either base carry is a multiple of its opposite gate. Otherwise the
 same two forbidden phase pairs are exact, with no base-size assumption. -/
theorem all_base_carries {p q a b d e c f:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (hp3:3≤p) (hq3:3≤q)
    (hd:2≤d) (he:2≤e) (hc:0<c) (hf:0<f)
    (ha:0<a) (hb:0<b) (hA:a+1+c+2≤q*e) (hB:b+1+f+2≤p*d)
    (hBack:∀l,p∣G q l↔d∣l) (hFor:∀l,q∣G p l↔e∣l)
    (hC:v p (G q d)=c) (hF:v q (G p e)=f):
    (∃ x y:ℕ,Den (p^x*q^y)=p^a*q^b) ↔
      (e∣c) ∨ (d∣f) ∨ (¬(d∣b+1 ∧ e∣a+c+1) ∧ ¬(e∣a+1 ∧ d∣b+f+1)):=by
  have hEquiv:(∃ x y:ℕ,Den (p^x*q^y)=p^a*q^b)↔
      ∃ x y:ℕ,x=a+v p (G q (y+1))+0∧y=b+v q (G p (x+1))+0:=by
    constructor
    · rintro ⟨x,y,hD⟩
      have hLedger:=CanonicalPairWitness.aux_ledger (H:=1) hp hq hpq ha hb
        (by decide) (by simp) (by simpa using hD)
      have hV (r:ℕ):v r 1=0:=by simp [v]
      simp [sig,hV] at hLedger
      exact ⟨x,y,by omega,by omega⟩
    · rintro ⟨x,y,hx,hy⟩
      exact ⟨x,y,ShallowPairBox.ledger_to_den hp hq (ne_of_lt hpq) (by omega) (by omega)⟩
  rw [hEquiv,GeneralShallowCore.four_modes (j:=0) (k:=0) hp hq hp3 hq3 hd he hc hf
    (by omega :a+1+c+0+2≤q*e) (by omega :b+1+f+0+2≤p*d) hBack hFor hC hF]
  simp only [add_zero]
  have add_of_dvd {s t u:ℕ} (h:s∣u): (s∣t+u↔s∣t):=by
    constructor
    · intro h'
      simpa using Nat.dvd_sub h' h
    · intro h'
      exact Nat.dvd_add h' h
  have no_pair {s t u:ℕ} (h:¬s∣u):¬(s∣t ∧ s∣t+u):=by
    rintro ⟨h1,h2⟩
    exact h (by simpa using Nat.dvd_sub h2 h1)
  by_cases hE:e∣c
  · have hEq :(e∣a+c+1)↔e∣a+1:=by
      simpa [add_assoc,add_comm c 1] using add_of_dvd (t:=a+1) hE
    tauto
  by_cases hD:d∣f
  · have hEq :(d∣b+f+1)↔d∣b+1:=by
      simpa [add_assoc,add_comm f 1] using add_of_dvd (t:=b+1) hD
    tauto
  have hNo1:¬(d∣b+1 ∧ d∣b+f+1):=by
    simpa [add_assoc,add_comm f 1] using no_pair (t:=b+1) hD
  have hNo2:¬(e∣a+1 ∧ e∣a+c+1):=by
    simpa [add_assoc,add_comm c 1] using no_pair (t:=a+1) hE
  tauto

#print axioms two_bad_phases
#print axioms all_base_carries
end WidePairBox
