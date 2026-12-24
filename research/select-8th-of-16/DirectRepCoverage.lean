import MinPivotUnionCoverage
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def coveredPair {n : ℕ} (W : ℕ) (i j : Fin n) : Bool :=
  W.testBit (16*i.val+j.val) || W.testBit (16*j.val+i.val)

theorem coveredPair_sound {n P k b : ℕ} {words : List ℕ} {i j : Fin n}
    (hw : ∀ w∈words, ∀ u v : Fin n,u≠v → w.testBit (16*u.val+v.val)=true →
      ∀ a t:Tree n, ¬ selectsWithin (.cmp u v a t) (rel (wordMatrix n P)) k b)
    (hne:i≠j) (hc:coveredPair (unionGroupMasks words) i j=true) :
    ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k b := by
  simp only [coveredPair,Bool.or_eq_true] at hc
  rcases hc with hc|hc
  · obtain ⟨w,hmem,hbit⟩:=unionGroupMasks_has hc
    exact hw w hmem i j hne hbit
  · obtain ⟨w,hmem,hbit⟩:=unionGroupMasks_has hc
    exact cmp_swap_forbidden hne.symm (hw w hmem j i hne.symm hbit)

/-- Direct representative coverage removes the per-query list and
class-pair word. Each actual union bit is already a proved forbidden
comparison. A second representative is required only for a class with
two or more vertices. -/
def directRepCoverageCheck {n : ℕ} (P k : ℕ) (Z : PackedTopo) (pivot : ℕ)
    (words : List ℕ) (cls second : Fin n→Fin n) : Bool :=
  let W:=unionGroupMasks words
  minPivotLeafCheck n P k Z pivot &&
  allFin n (fun i=>packedTwinCheck P i (cls i)) &&
  allFin n (fun i=>cls (cls i)==cls i) &&
  allFin n (fun i=>if i==cls i then true else
    let s:=second (cls i)
    decide (s≠cls i ∧ cls s=cls i) && coveredPair W (cls i) s) &&
  let reps:=(List.finRange n).filter fun i=>cls i==i
  reps.all (fun i=>reps.all fun j=>
    if i==j || wordMatrix n P i j || wordMatrix n P j i then true
    else coveredPair W i j)

theorem directRepCoverageCheck_sound {n P k b : ℕ} {Z : PackedTopo} {pivot : ℕ}
    {words : List ℕ} {cls second : Fin n→Fin n}
    (h16:n≤16)
    (hw : ∀ w∈words, ∀ i j:Fin n,i≠j → w.testBit (16*i.val+j.val)=true →
      ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k (b+1))
    (h:directRepCoverageCheck P k Z pivot words cls second=true) :
    Hard (wordMatrix n P) k (b+1) := by
  simp only [directRepCoverageCheck,Bool.and_eq_true,allFin_iff,beq_iff_eq,
    List.all_eq_true,List.mem_filter,List.mem_finRange,true_and] at h
  obtain ⟨⟨⟨⟨hl,htwin⟩,hfix⟩,hsecond⟩,hreps⟩:=h
  have ht : ∀ i,Twins (wordMatrix n P) i (cls i) :=
    fun i=>twinsB_sound (packedTwinCheck_sound h16 (htwin i))
  apply noSelection_of_forbidden_first (rel (wordMatrix n P)) k b (minPivotLeafCheck_sound h16 hl)
  intro i j hne hij hji
  have hp:wordMatrix n P i j=false:=by cases e:wordMatrix n P i j <;> simp_all [rel]
  have hq:wordMatrix n P j i=false:=by cases e:wordMatrix n P j i <;> simp_all [rel]
  by_cases hc:cls i=cls j
  · let x:=if i=cls i then j else i
    have hcx:cls x=cls i:=by dsimp [x];split <;> simp [hc]
    have hx:x≠cls x:=by
      dsimp [x]
      split
      · rename_i he
        intro h
        exact hne (he.trans (hc.trans h.symm))
      · assumption
    have hh:=hsecond x
    simp only [if_neg hx,Bool.and_eq_true,decide_eq_true_eq] at hh
    rw [hcx] at hh
    obtain ⟨⟨hnS,hclsS⟩,hbit⟩:=hh
    let c:=cls i
    let s:=second c
    have hs:Twins (wordMatrix n P) s c := by
      change Twins (wordMatrix n P) (second (cls i)) (cls i)
      have hh:=ht (second (cls i))
      rw [hclsS] at hh
      exact hh
    have hj:Twins (wordMatrix n P) j c := by
      change Twins (wordMatrix n P) j (cls i)
      rw [hc]
      exact ht j
    have hf:=coveredPair_sound hw hnS.symm hbit
    exact twinPair_forbidden hne hnS.symm (ht i) (hj.trans hs.symm) hf
  · have hp':wordMatrix n P (cls i) (cls j)=false:=by
      rw [←(ht i).1 (cls j),←(ht j).2 i]
      exact hp
    have hq':wordMatrix n P (cls j) (cls i)=false:=by
      rw [←(ht j).1 (cls i),←(ht i).2 j]
      exact hq
    have hh:=hreps (cls i) (hfix i) (cls j) (hfix j)
    have hh':coveredPair (unionGroupMasks words) (cls i) (cls j)=true:=by
      simpa [hc,hp',hq'] using hh
    exact twinPair_forbidden hne hc (ht i) (ht j) (coveredPair_sound hw hc hh')

theorem directRepCoverageCheck_topo {n P k : ℕ} {Z : PackedTopo} {pivot : ℕ}
    {words : List ℕ} {cls second : Fin n→Fin n} (hn:0<n)
    (h:directRepCoverageCheck P k Z pivot words cls second=true) :
    packedTopoCheck n P Z=true := by
  simp only [directRepCoverageCheck,Bool.and_eq_true] at h
  have hh:=h.1.1.1.1
  simp only [minPivotLeafCheck,dif_pos hn,Bool.and_eq_true] at hh
  exact hh.1.1

#print axioms directRepCoverageCheck_sound
end SelectionProjection.Certificate.WideGeneral
