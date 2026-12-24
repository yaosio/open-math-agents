import PopRankCut
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def witnessNoXYCheck {n m:ℕ} (P:ℕ) (C:CutData n m) (ds us:Array ℕ) : Bool :=
  allFin n (fun i=>if C.d.testBit i.val then
    let j:=ds[i.val]!
    decide (j<n) && P.testBit (16*i.val+j) && !C.u.testBit j
    else true) &&
  allFin n (fun i=>if C.u.testBit i.val then
    let j:=us[i.val]!
    decide (j<n) && P.testBit (16*j+i.val) && !C.d.testBit j
    else true)

theorem witnessNoXY_toPacked {n m P:ℕ} {C:CutData n m} {ds us:Array ℕ}
    (h16:n≤16) (h:witnessNoXYCheck P C ds us=true) :
    packedNoXYCheck P C=true := by
  simp only [witnessNoXYCheck,Bool.and_eq_true,allFin_iff] at h
  simp only [packedNoXYCheck,allFin_iff,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq]
  intro i
  constructor
  · cases hd:C.d.testBit i.val
    · exact Or.inl rfl
    · right
      have hh:=h.1 i
      simp only [hd,if_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hh
      obtain ⟨⟨hj,he⟩,hu⟩:=hh
      intro heq
      let j:Fin n:=⟨ds[i.val]!,hj⟩
      have hb:wordMatrix n P i j=true:=he
      have hb':= (croppedRow_subset h16 i).mp heq j hb
      simpa [j,hu] using hb'
  · cases hu:C.u.testBit i.val
    · exact Or.inl rfl
    · right
      have hh:=h.2 i
      simp only [hu,if_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hh
      obtain ⟨⟨hj,he⟩,hd⟩:=hh
      intro heq
      let j:Fin n:=⟨us[i.val]!,hj⟩
      have hb:wordMatrix n P j i=true:=he
      have ht:wordMatrix n (transposeWord16 P) i j=true:=by
        rw [transposeWord_eq_dual h16];exact hb
      have hb':=(croppedRow_subset h16 i).mp heq j ht
      simpa [j,hd] using hb'

#print axioms witnessNoXY_toPacked
end SelectionProjection.Certificate.WideGeneral
