import PlaneConstants
import PlaneRefSound
namespace SelectionProjection.Certificate.WideGeneral
open Finset MaskGeneral

theorem planeWord_zero (width l n:ℕ):planeWord 0 width l n=0:=by
  apply Nat.eq_of_testBit_eq
  simp [planeWord_bit]

/-- All cut-mask geometry except the rank cardinalities is a handful
of whole-table bitwise operations. -/
def planeCutMasksCheck (P F D U S width:ℕ):Bool :=
  decide (D|||U|||S=F ∧ D&&&U=0 ∧ D&&&S=0 ∧ U&&&S=0 ∧
    P&&&planeRect (U|||S) D width=0 ∧ P&&&planeRect U (D|||S) width=0)

theorem planeCutMasks_extract {P F D U S width l:ℕ} (hl:l<width)
    (h:planeCutMasksCheck P F D U S width=true):
    let p:=planeWord P width l 256
    let f:=planeWord F width l 16
    let d:=planeWord D width l 16
    let u:=planeWord U width l 16
    let s:=planeWord S width l 16
    d|||u|||s=f ∧ d&&&u=0 ∧ d&&&s=0 ∧ u&&&s=0 ∧
    p&&&rectWord (u|||s) d=0 ∧ p&&&rectWord u (d|||s)=0 := by
  simp only [planeCutMasksCheck,decide_eq_true_eq] at h
  obtain ⟨hF,hDU,hDS,hUS,hD,hU⟩:=h
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [planeWord_or] using congrArg (fun w:ℕ=>planeWord w width l 16) hF
  · simpa only [planeWord_and,planeWord_zero] using congrArg (fun w:ℕ=>planeWord w width l 16) hDU
  · simpa only [planeWord_and,planeWord_zero] using congrArg (fun w:ℕ=>planeWord w width l 16) hDS
  · simpa only [planeWord_and,planeWord_zero] using congrArg (fun w:ℕ=>planeWord w width l 16) hUS
  · simpa only [planeWord_and,planeWord_rect hl,planeWord_or,planeWord_zero] using
      congrArg (fun w:ℕ=>planeWord w width l 256) hD
  · simpa only [planeWord_and,planeWord_rect hl,planeWord_or,planeWord_zero] using
      congrArg (fun w:ℕ=>planeWord w width l 256) hU

/-- The packed disjointness and ideal/filter checks recover the exact
semantic conditions needed by the route-based cut theorem. -/
theorem localCutMasks_sound {n p d u s:ℕ} (h16:n≤16)
    (hF:d|||u|||s=2^n-1) (hDU:d&&&u=0) (hDS:d&&&s=0) (hUS:u&&&s=0)
    (hD:p&&&rectWord (u|||s) d=0) (hU:p&&&rectWord u (d|||s)=0):
    d<2^n ∧ u<2^n ∧ s<2^n ∧
    Disjoint (maskSet n d) (maskSet n u) ∧
    (∀ i:Fin n,s.testBit i.val=true ↔ i∉maskSet n d ∧ i∉maskSet n u) ∧
    (∀ x y,rel (wordMatrix n p) x y→y∈maskSet n d→x∈maskSet n d) ∧
    (∀ x y,rel (wordMatrix n p) x y→x∈maskSet n u→y∈maskSet n u) := by
  have hparts (i:ℕ):((d.testBit i||u.testBit i)||s.testBit i)=decide (i<n):=by
    have h:=congrArg (fun z:ℕ=>z.testBit i) hF
    simpa only [Nat.testBit_or,Nat.testBit_two_pow_sub_one] using h
  have hd:d<2^n:=by
    by_contra! h
    obtain ⟨i,hi,ht⟩:=Nat.exists_ge_and_testBit_of_ge_two_pow h
    have hh:=hparts i
    simp [ht,not_lt.mpr hi] at hh
  have hu:u<2^n:=by
    by_contra! h
    obtain ⟨i,hi,ht⟩:=Nat.exists_ge_and_testBit_of_ge_two_pow h
    have hh:=hparts i
    simp [ht,not_lt.mpr hi] at hh
  have hs:s<2^n:=by
    by_contra! h
    obtain ⟨i,hi,ht⟩:=Nat.exists_ge_and_testBit_of_ge_two_pow h
    have hh:=hparts i
    simp [ht,not_lt.mpr hi] at hh
  refine ⟨hd,hu,hs,?_,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have hdi:d.testBit i.val=true:=by simpa [maskSet] using hi
    have hui:u.testBit i.val=true:=by simpa [maskSet] using hj
    have h:=(and_eq_zero_iff_bits _ _).mp hDU _ hdi
    rw [hui] at h; contradiction
  · intro i
    have hp:=hparts i.val
    simp only [i.isLt,decide_true] at hp
    have hds:=congrArg (fun z:ℕ=>z.testBit i.val) hDS
    have hus:=congrArg (fun z:ℕ=>z.testBit i.val) hUS
    simp only [Nat.testBit_and,Nat.zero_testBit] at hds hus
    simp only [maskSet,Finset.mem_filter,Finset.mem_univ,true_and]
    cases hd':d.testBit i.val <;> cases hu':u.testBit i.val <;>
      cases hs':s.testBit i.val <;> simp_all
  · intro x y hp hy
    let x':Fin 16:=⟨x.val,x.isLt.trans_le h16⟩
    let y':Fin 16:=⟨y.val,y.isLt.trans_le h16⟩
    have hdy:d.testBit y.val=true:=by simpa [maskSet] using hy
    have hh:=(and_eq_zero_iff_bits _ _).mp hD (16*x.val+y.val) hp
    change (rectWord (u|||s) d).testBit (16*x'.val+y'.val)=false at hh
    rw [rectWord_bit,Nat.testBit_or] at hh
    have h:=hparts x.val
    simp only [x.isLt,decide_true] at h
    simp only [maskSet,Finset.mem_filter,Finset.mem_univ,true_and]
    change ((u.testBit x.val||s.testBit x.val)&&d.testBit y.val)=false at hh
    cases a:d.testBit x.val <;> cases b:u.testBit x.val <;> cases c:s.testBit x.val <;> simp_all
  · intro x y hp hx
    let x':Fin 16:=⟨x.val,x.isLt.trans_le h16⟩
    let y':Fin 16:=⟨y.val,y.isLt.trans_le h16⟩
    have hux:u.testBit x.val=true:=by simpa [maskSet] using hx
    have hh:=(and_eq_zero_iff_bits _ _).mp hU (16*x.val+y.val) hp
    change (rectWord u (d|||s)).testBit (16*x'.val+y'.val)=false at hh
    rw [rectWord_bit,Nat.testBit_or] at hh
    have h:=hparts y.val
    simp only [y.isLt,decide_true] at h
    simp only [maskSet,Finset.mem_filter,Finset.mem_univ,true_and]
    change (u.testBit x.val&&(d.testBit y.val||s.testBit y.val))=false at hh
    cases a:d.testBit y.val <;> cases b:u.testBit y.val <;> cases c:s.testBit y.val <;> simp_all

theorem planeAscending_sound {P width l n:ℕ} (hl:l<width) (hn:n≤16)
    (h:P&&&planeAscendingMask width=P):
    ∀ i j:Fin n,rel (wordMatrix n (planeWord P width l 256)) i j→i<j := by
  intro i j hrel
  have hh: (planeWord P width l 256).testBit (16*i.val+j.val)=true:=hrel
  rw [planeWord_bit,Bool.and_eq_true] at hh
  have hb:=(and_eq_left_iff_bits _ _).mp h _ hh.2
  let i':Fin 16:=⟨i.val,i.isLt.trans_le hn⟩
  let j':Fin 16:=⟨j.val,j.isLt.trans_le hn⟩
  change (planeAscendingMask width).testBit (width*(16*i'.val+j'.val)+l)=true at hb
  rw [planeAscendingMask_bit hl,decide_eq_true_eq] at hb
  exact hb

#print axioms localCutMasks_sound
#print axioms planeAscending_sound
end SelectionProjection.Certificate.WideGeneral
