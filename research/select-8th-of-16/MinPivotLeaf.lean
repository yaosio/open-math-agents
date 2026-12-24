import TwoTopoLeaf
import PackedBlockProjection
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def minPivotVal {n : ℕ} (P : Matrix n) (p : Fin n) (f : Fin n→Fin n)
    (i : Fin n) : ℕ :=
  if P i p then (f i).val else if i=p then n+(f i).val else 2*n+(f i).val

theorem minPivotVal_injective {n : ℕ} {P : Matrix n} {p : Fin n} {f : Fin n→Fin n}
    (hi:Function.Injective f) : Function.Injective (minPivotVal P p f) := by
  have hmod (i:Fin n) : minPivotVal P p f i % n=(f i).val := by
    unfold minPivotVal
    by_cases hip:P i p=true
    · simp [hip,Nat.mod_eq_of_lt (f i).isLt]
    · have hfalse:P i p=false:=Bool.eq_false_of_not_eq_true hip
      simp only [hfalse,Bool.false_eq_true,if_false]
      split <;> simp [Nat.add_mod,Nat.mod_eq_of_lt (f i).isLt]
  intro i j h
  apply hi
  apply Fin.ext
  rw [←hmod i,←hmod j,h]

theorem minPivotVal_preserves {n : ℕ} {P : Matrix n} {p : Fin n} {f : Fin n→Fin n}
    (hf:∀ i j,rel P i j→f i<f j)
    (hid:∀ i j,rel P i j→P j p=true→P i p=true) :
    ∀ i j,rel P i j→minPivotVal P p f i<minPivotVal P p f j := by
  intro i j hij
  have hlt:=(hf i j hij)
  have hfi:=(f i).isLt
  have hfj:=(f j).isLt
  unfold minPivotVal
  cases hj:P j p with
  | true=>
    have hi:=hid i j hij hj
    simp [hi,hj,hlt]
  | false=>
    by_cases he:j=p
    · subst j
      have hi:P i p=true:=hij
      simp [hi,hj]
      omega
    · simp only [hj,Bool.false_eq_true,if_false,he]
      cases hi:P i p <;> by_cases hie:i=p <;> simp [hi,hie] <;> omega

theorem minPivotVal_rank {n : ℕ} {P : Matrix n} {p : Fin n} {f : Fin n→Fin n}
    (hirr:P p p=false) :
    (Finset.univ.filter fun i=>minPivotVal P p f i<minPivotVal P p f p).card=predCount P p := by
  rw [predCount,countFin_eq]
  congr 1
  apply Finset.filter_congr
  intro i _
  unfold minPivotVal
  simp only [hirr,Bool.false_eq_true,if_false,if_true]
  have hfi:=(f i).isLt
  have hfp:=(f p).isLt
  cases hi:P i p <;> by_cases he:i=p <;> simp_all <;> omega

def minPivotLeafCheck (n P k : ℕ) (Z : PackedTopo) (pivot : ℕ) : Bool :=
  if hn:0<n then
    let p:Fin n:=⟨pivot%n,Nat.mod_lt _ hn⟩
    let D:=croppedRow n (transposeWord16 P) p.val
    packedTopoCheck n P Z &&
    decide ((Z.rank hn p).val=k ∧ predCount (wordMatrix n P) p<k) &&
    decide (P&&&fastRect (retainedWord n D 0) D=0)
  else false

theorem minPivotLeafCheck_sound {n P k b : ℕ} {Z : PackedTopo} {pivot : ℕ}
    (h16:n≤16) (h:minPivotLeafCheck n P k Z pivot=true) :
    ∀ e:Fin n, ¬ selectsWithin (.leaf e) (rel (wordMatrix n P)) k b := by
  by_cases hn:0<n
  · simp only [minPivotLeafCheck,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hZ,⟨h1,h2⟩⟩,hd⟩:=h
    obtain ⟨hi,hp⟩:=packedTopoCheck_sound hn h16 hZ
    let p:Fin n:=⟨pivot%n,Nat.mod_lt _ hn⟩
    let D:=croppedRow n (transposeWord16 P) p.val
    have hD (i:Fin n) : D.testBit i.val=wordMatrix n P i p := by
      change (croppedRow n (transposeWord16 P) p.val).testBit i.val=_
      rw [croppedRow_bit h16 p i,transposeWord_eq_dual h16]
      rfl
    have hid:∀ i j,rel (wordMatrix n P) i j→wordMatrix n P j p=true→wordMatrix n P i p=true := by
      intro i j hij hj
      have hj':D.testBit j.val=true:=by rwa [hD j]
      have hx:=(and_eq_zero_iff_bits _ _).mp hd (16*i.val+j.val)
        (show P.testBit _=true from hij)
      change (fastRect (retainedWord n D 0) D).testBit (16*i.val+j.val)=false at hx
      rw [fastRect_bit_fin h16 _ _ i j,retainedWord_correct] at hx
      simp [hj'] at hx
      rwa [hD i] at hx
    intro e hs
    by_cases he:e=p
    · subst e
      have hpp:wordMatrix n P p p=false:=by
        cases hh:wordMatrix n P p p
        · rfl
        · exact False.elim (lt_irrefl _ (hp p p hh))
      let v:=minPivotVal (wordMatrix n P) p (Z.rank hn)
      have hz:=(hs v (minPivotVal_injective hi) (minPivotVal_preserves hp hid)).1
      change (Finset.univ.filter fun i=>v i<v p).card=k at hz
      rw [minPivotVal_rank hpp] at hz
      change predCount (wordMatrix n P) p<k at h2
      exact (ne_of_lt h2) hz
    · have h0:=selectedLeaf_rank (Z.rank hn) hi hp hs
      exact he (hi (Fin.ext (h0.trans h1.symm)))
  · simp [minPivotLeafCheck,hn] at h

#print axioms minPivotLeafCheck_sound
end SelectionProjection.Certificate.WideGeneral
