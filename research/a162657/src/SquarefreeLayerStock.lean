import SquarefreeLayerResidue
namespace SquarefreeLayerStock
open Finset Polynomial Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open scoped BigOperators Nat
set_option maxHeartbeats 8000000

/-- A fixed prime can fund at most two distinct squarefree cyclotomic
indices: its order, and the order times that prime. -/
theorem two_indices {p d r:ℕ} (hd:1<d) (hs:Squarefree d) (hr:r.Prime)
    (hD:r∣((cyclotomic d ℤ).eval (p:ℤ)).natAbs):
    d=orderOf (p:ZMod r)∨d=r*orderOf (p:ZMod r):=by
  have ho:=CompositePrimitiveSupply.order_of_cyclo_dvd (by omega :d≠0) hr hD
  have he:=Nat.ordProj_mul_ordCompl_eq_self d r
  change r^d.factorization r*ordCompl[r] d=d at he
  rw [←ho] at he
  have hf: d.factorization r≤1:=(Nat.squarefree_iff_factorization_le_one (by omega :d≠0)).mp hs r
  rcases (show d.factorization r=0∨d.factorization r=1 by omega) with h|h
  · left;simpa [h,eq_comm] using he
  · right;simpa [h,eq_comm] using he

/-- Any finite set of squarefree indices d>1 yields at least half as
many distinct low-charge root primes. Includes nonprimitive roots:
each has multiplicity at most two across those indices. -/
theorem roots {p L:ℕ} (hp:p.Prime) (hp3:3≤p)
    (I:Finset ℕ) (hI:∀d∈I,1<d∧Odd d∧Squarefree d∧d∣L):
    ∃V:Finset ℕ,I.card≤2*V.card∧
    ∀r∈V,r.Prime∧r≠2∧r≠p∧r∣G p L∧v p (r+1)≤1∧
      ∃d∈I,r∣((cyclotomic d ℤ).eval (p:ℤ)).natAbs:=by
  classical
  have ex(d:ℕ)(hd:d∈I):∃r:ℕ,r.Prime∧r∣((cyclotomic d ℤ).eval (p:ℤ)).natAbs∧v p (r+1)≤1:=
    SquarefreeLayerResidue.low_root hp hp3 (hI d hd).1 (hI d hd).2.2.1
  let R:=fun d:ℕ=>if hd:d∈I then Classical.choose (ex d hd) else 0
  have hR(d:ℕ)(hd:d∈I):(R d).Prime∧R d∣((cyclotomic d ℤ).eval (p:ℤ)).natAbs∧v p (R d+1)≤1:=by
    unfold R
    rw [dif_pos hd]
    exact Classical.choose_spec (ex d hd)
  let V:=I.image R
  have hCard:I.card≤2*V.card:=by
    apply Finset.card_le_mul_card_image I 2
    intro r hr
    have hSub:{d∈I|R d=r}⊆{orderOf (p:ZMod r),r*orderOf (p:ZMod r)}:=by
      intro d hd
      obtain ⟨hi,he⟩:=Finset.mem_filter.mp hd
      have hR':=hR d hi
      rw [he] at hR'
      have hTwo:=two_indices (hI d hi).1 (hI d hi).2.2.1 hR'.1 hR'.2.1
      simpa using hTwo
    exact (Finset.card_le_card hSub).trans (by
      calc
        ({orderOf (p:ZMod r),r*orderOf (p:ZMod r)}:Finset ℕ).card≤({r*orderOf (p:ZMod r)}:Finset ℕ).card+1:=Finset.card_insert_le _ _
        _=2:=by simp)
  refine ⟨V,hCard,?_⟩
  intro r hr
  obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hr
  have hP:=hR d hd
  have hdI:=hI d hd
  have hFund:R d∣G p L:=hP.2.1.trans (SquarefreeLayerResidue.cyclo_funds hp.one_lt hdI.1 hdI.2.2.2)
  have hPay:R d∣G p d:=hP.2.1.trans (SquarefreeLayerResidue.cyclo_funds hp.one_lt hdI.1 (dvd_refl _))
  have h2:R d≠2:=by
    intro he
    have hm:=Nat.mod_eq_zero_of_dvd (he ▸ hPay :2∣G p d)
    rw [G_mod_one (by decide :1<2) (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)))] at hm
    have hh:=Nat.odd_iff.mp hdI.2.1
    omega
  have hNotP:R d≠p:=fun he=>own_not_dvd hp.one_lt (by omega) (he ▸ hPay)
  exact ⟨hP.1,h2,hNotP,hFund,hP.2.2,d,hd,hP.2.1⟩

/-- A small squarefree layer cannot produce a q-collision. -/
theorem small_stock {p q L:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hQuiet:¬q∣G p L)
    (I:Finset ℕ) (hI:∀d∈I,1<d∧Odd d∧Squarefree d∧d∣L∧p^d<2*q):
    ∃V:Finset ℕ,I.card≤2*V.card∧∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣G p L∧v p (r+1)≤1∧¬q∣r+1:=by
  obtain ⟨V,hCard,hV⟩:=roots hp hp3 I (by
    intro d hd
    obtain ⟨h1,h2,h3,h4,h5⟩:=hI d hd
    exact ⟨h1,h2,h3,h4⟩)
  refine ⟨V,hCard,?_⟩
  intro r hr
  obtain ⟨hrP,hr2,hrp,hrD,hrV,d,hd,hrC⟩:=hV r hr
  have hrPay:=hrC.trans (SquarefreeLayerResidue.cyclo_funds hp.one_lt (hI d hd).1 (dvd_refl _))
  have hrq:r≠q:=fun he=>hQuiet (he ▸ hrD)
  refine ⟨hrP,hr2,hrp,hrq,hrD,hrV,?_⟩
  intro hh
  have hE:2∣r+1:=by
    have ho:=Nat.odd_iff.mp (hrP.odd_of_ne_two hr2)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hC:(2:ℕ).Coprime q:=(Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hBound:=Nat.le_of_dvd (Nat.succ_pos r) (hC.mul_dvd_of_dvd_of_dvd hE hh)
  have hd1:1<d:=(hI d hd).1
  have hRoot:=Nat.le_of_dvd (Gpos p d (by omega)) hrPay
  have hGeom:=PairGateContraction.geom_lt hp.two_le d
  have hSmall: p^d<2*q:=(hI d hd).2.2.2.2
  omega

/-- Squarefree composite indices replace the earlier linear prime-divisor
reserve threshold; no reciprocity, p mod 4 or reverse-quiet assumptions. -/
theorem squarefree_reserve {p q a b E j:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hj:0<j)
    (hBP:v p (G 2 (E+1))=j) (hBQ:v q (G 2 (E+1))=0)
    (hQuiet:¬q∣G p (a+v p (G q (b+1))+j+1))
    (I:Finset ℕ) (hCard:2*(E+j-1)≤I.card)
    (hI:∀d∈I,1<d∧Odd d∧Squarefree d∧d∣a+v p (G q (b+1))+j+1∧p^d<2*q):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨V,hVCard,hV⟩:=small_stock hp hq hpq hp3 hQuiet I hI
  exact ArbitraryCreditReserve.split_bank hp hq hpq hp3 ha hb hj hBP hBQ hQuiet V (by omega) hV
/-- A q marker in a squarefree cyclotomic index guarantees q-neutral
credit for every eligible root, primitive OR nonprimitive. No size
threshold on d, no quadratic reciprocity restriction on p. -/
theorem marker_neutral {p q d r:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (hd:1<d) (hs:Squarefree d) (hqD:q∣d) (hr:r.Prime) (hrp:r≠p) (hrq:r≠q)
    (hrC:r∣((cyclotomic d ℤ).eval (p:ℤ)).natAbs):¬q∣r+1:=by
  let _ : Fact r.Prime:=⟨hr⟩
  have hO:q∣orderOf (p:ZMod r):=by
    rcases two_indices hd hs hr hrC with h|h
    · rwa [h] at hqD
    · rw [h] at hqD
      exact (hq.dvd_mul.mp hqD).resolve_left (fun hh=>hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp hh).symm)
  have hNZ:(p:ZMod r)≠0:=fun hh=>hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hh))
  have hQM:q∣r-1:=hO.trans (ZMod.orderOf_dvd_card_sub_one hNZ)
  intro hh
  have h2:=Nat.dvd_sub hh hQM
  rw [show r+1-(r-1)=2 by have hp:=hr.pos;omega] at h2
  exact (Nat.not_dvd_of_pos_of_lt (by decide :0<2) (by have hh:=hp.two_le;omega)) h2

/-- Arbitrarily large squarefree layers containing q supply low-credit
q-neutral roots, with only the exact two-to-one count loss. -/
theorem marker_stock {p q L:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hQuiet:¬q∣G p L)
    (I:Finset ℕ) (hI:∀d∈I,1<d∧Odd d∧Squarefree d∧d∣L∧q∣d):
    ∃V:Finset ℕ,I.card≤2*V.card∧∀r∈V,r.Prime∧r≠2∧r≠p∧r≠q∧r∣G p L∧v p (r+1)≤1∧¬q∣r+1:=by
  obtain ⟨V,hCard,hV⟩:=roots hp hp3 I (by
    intro d hd
    obtain ⟨h1,h2,h3,h4,h5⟩:=hI d hd
    exact ⟨h1,h2,h3,h4⟩)
  refine ⟨V,hCard,?_⟩
  intro r hr
  obtain ⟨hrP,hr2,hrp,hrD,hrV,d,hd,hrC⟩:=hV r hr
  have hrq:r≠q:=fun he=>hQuiet (he ▸ hrD)
  exact ⟨hrP,hr2,hrp,hrq,hrD,hrV,marker_neutral hp hq hpq (hI d hd).1 (hI d hd).2.2.1 (hI d hd).2.2.2.2 hrP hrp hrq hrC⟩

#print axioms marker_neutral
#print axioms marker_stock
#print axioms two_indices
#print axioms roots
#print axioms small_stock
#print axioms squarefree_reserve
end SquarefreeLayerStock
