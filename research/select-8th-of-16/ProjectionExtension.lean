import ProjectionWitness
import Mathlib.Data.Finset.Lattice.Fold
namespace SelectionProjection

/-- A finite prefix/suffix cut with a bijection between the retained
keys and the reduced index type. -/
structure Cut (n m:ℕ) where
  D : Finset (Fin n)
  U : Finset (Fin n)
  keep:Fin n→Option (Fin m)
  embed:Fin m→Fin n
  disjoint:Disjoint D U
  retained:∀i:Fin n,keep i≠none ↔ i∉D∧i∉U
  ret:∀j:Fin m,keep (embed j)=some j
  back:∀i:Fin n,∀j:Fin m,keep i=some j→embed j=i
  card:D.card+m+U.card=n

def maxVal {n:ℕ} (v:Fin n→ℕ):ℕ:=Finset.univ.sup v
theorem le_maxVal {n:ℕ} (v:Fin n→ℕ) (i:Fin n):v i≤maxVal v:=
  Finset.le_sup (f:=v) (Finset.mem_univ i)

def Cut.extend {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (w:Fin m→ℕ) (i:Fin n):ℕ:=
  match C.keep i with
  | some j => maxVal z+1+w j
  | none => if i∈C.D then z i else maxVal z+maxVal w+2+z i

theorem Cut.keep_none_D {n m:ℕ} (C:Cut n m) {i:Fin n} (h:i∈C.D):C.keep i=none:=by
  by_contra! hn
  exact ((C.retained i).mp hn).1 h
theorem Cut.keep_none_U {n m:ℕ} (C:Cut n m) {i:Fin n} (h:i∈C.U):C.keep i=none:=by
  by_contra! hn
  exact ((C.retained i).mp hn).2 h
theorem Cut.none_in_blocks {n m:ℕ} (C:Cut n m) {i:Fin n} (h:C.keep i=none):i∈C.D∨i∈C.U:=by
  by_contra! hN
  exact ((C.retained i).mpr hN) h
theorem Cut.some_outside {n m:ℕ} (C:Cut n m) {i:Fin n} {j:Fin m} (h:C.keep i=some j):i∉C.D∧i∉C.U:=
  (C.retained i).mp (by rw [h];simp)
theorem Cut.embed_injective {n m:ℕ} (C:Cut n m):Function.Injective C.embed:=by
  intro i j h
  have hh:=congrArg C.keep h
  rw [C.ret i,C.ret j] at hh
  exact Option.some.inj hh

theorem Cut.extend_D {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (w:Fin m→ℕ)
    {i:Fin n} (hi:i∈C.D):C.extend z w i=z i:=by simp [extend,C.keep_none_D hi,hi]
theorem Cut.extend_U {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (w:Fin m→ℕ)
    {i:Fin n} (hi:i∈C.U):C.extend z w i=maxVal z+maxVal w+2+z i:=by
  have hD:i∉C.D:=fun h=> (Finset.disjoint_left.mp C.disjoint h hi)
  simp [extend,C.keep_none_U hi,hD]
theorem Cut.extend_keep {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (w:Fin m→ℕ)
    {i:Fin n} {j:Fin m} (hi:C.keep i=some j):C.extend z w i=maxVal z+1+w j:=by
  simp [extend,hi]
theorem Cut.D_below_keep {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (w:Fin m→ℕ)
    {i j:Fin n} {j':Fin m} (hi:i∈C.D) (hj:C.keep j=some j'):C.extend z w i<C.extend z w j:=by
  rw [C.extend_D z w hi,C.extend_keep z w hj]
  have :=le_maxVal z i
  omega
theorem Cut.keep_below_U {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (w:Fin m→ℕ)
    {i j:Fin n} {i':Fin m} (hi:C.keep i=some i') (hj:j∈C.U):C.extend z w i<C.extend z w j:=by
  rw [C.extend_U z w hj,C.extend_keep z w hi]
  have :=le_maxVal w i'
  omega
theorem Cut.D_below_U {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (w:Fin m→ℕ)
    {i j:Fin n} (hi:i∈C.D) (hj:j∈C.U):C.extend z w i<C.extend z w j:=by
  rw [C.extend_D z w hi,C.extend_U z w hj]
  have :=le_maxVal z i
  omega

theorem Cut.extend_injective {n m:ℕ} (C:Cut n m) {z:Fin n→ℕ} {w:Fin m→ℕ}
    (hz:Function.Injective z) (hw:Function.Injective w):Function.Injective (C.extend z w):=by
  intro i j h
  cases hi:C.keep i <;> cases hj:C.keep j
  · rcases C.none_in_blocks hi with hD|hU <;> rcases C.none_in_blocks hj with hD'|hU'
    · rw [C.extend_D z w hD,C.extend_D z w hD'] at h
      exact hz h
    · exact False.elim ((C.D_below_U z w hD hU').ne h)
    · exact False.elim ((C.D_below_U z w hD' hU).ne h.symm)
    · rw [C.extend_U z w hU,C.extend_U z w hU'] at h
      exact hz (by omega)
  · rcases C.none_in_blocks hi with hD|hU
    · exact False.elim ((C.D_below_keep z w hD hj).ne h)
    · exact False.elim ((C.keep_below_U z w hj hU).ne h.symm)
  · rcases C.none_in_blocks hj with hD|hU
    · exact False.elim ((C.D_below_keep z w hD hi).ne h.symm)
    · exact False.elim ((C.keep_below_U z w hi hU).ne h)
  · rename_i a b
    rw [C.extend_keep z w hi,C.extend_keep z w hj] at h
    have hEq:a=b:=hw (by omega)
    exact (C.back i a hi).symm.trans (hEq ▸ C.back j b hj)

theorem Cut.keep_order {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (w:Fin m→ℕ) :
    ∀i j i' j',C.keep i=some i'→C.keep j=some j'→
      (C.extend z w i<C.extend z w j↔w i'<w j'):=by
  intro i j i' j' hi hj
  rw [C.extend_keep z w hi,C.extend_keep z w hj]
  omega

#print axioms Cut.extend_injective
#print axioms Cut.keep_order
end SelectionProjection

namespace SelectionProjection

/-- Fixed comparisons outside the retained middle are independent of
the retained input. D is lower, U upper, both internally ordered by z. -/
def Cut.fixed {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (i j:Fin n):Bool:=
  if i∈C.D then if j∈C.D then decide (z i<z j) else true
  else if i∈C.U then if j∈C.U then decide (z i<z j) else false
  else if j∈C.D then false else true

theorem Cut.disjoint_DU {n m:ℕ} (C:Cut n m) {i:Fin n} (hi:i∈C.D):i∉C.U:=
  fun h=>(Finset.disjoint_left.mp C.disjoint hi h)
theorem Cut.disjoint_UD {n m:ℕ} (C:Cut n m) {i:Fin n} (hi:i∈C.U):i∉C.D:=
  fun h=>(Finset.disjoint_left.mp C.disjoint h hi)

theorem Cut.fixed_order {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (w:Fin m→ℕ):
    ∀i j,(C.keep i=none∨C.keep j=none)→
      (C.extend z w i<C.extend z w j↔C.fixed z i j=true):=by
  intro i j h
  cases hi:C.keep i <;> cases hj:C.keep j
  · rcases C.none_in_blocks hi with hD|hU <;> rcases C.none_in_blocks hj with hD'|hU'
    · rw [C.extend_D z w hD,C.extend_D z w hD']
      simp [fixed,hD,hD']
    · simp [fixed,hD,C.disjoint_UD hU',C.D_below_U z w hD hU']
    · simp [fixed,C.disjoint_UD hU,hU,C.disjoint_DU hD',not_lt_of_gt (C.D_below_U z w hD' hU)]
    · rw [C.extend_U z w hU,C.extend_U z w hU']
      simp [fixed,C.disjoint_UD hU,hU,hU']
  · rcases C.none_in_blocks hi with hD|hU
    · simp [fixed,hD,(C.some_outside hj).1,C.D_below_keep z w hD hj]
    · simp [fixed,C.disjoint_UD hU,hU,(C.some_outside hj).2,not_lt_of_gt (C.keep_below_U z w hj hU)]
  · rcases C.none_in_blocks hj with hD|hU
    · simp [fixed,(C.some_outside hi).1,(C.some_outside hi).2,hD,not_lt_of_gt (C.D_below_keep z w hD hi)]
    · simp [fixed,(C.some_outside hi).1,(C.some_outside hi).2,C.disjoint_UD hU,C.keep_below_U z w hi hU]
  · simp [hi,hj] at h

theorem Cut.extend_respects {n m:ℕ} (C:Cut n m) (P:Fin n→Fin n→Prop)
    (Q:Fin m→Fin m→Prop) (z:Fin n→ℕ) (w:Fin m→ℕ)
    (hIdeal:∀i j,P i j→j∈C.D→i∈C.D)
    (hFilter:∀i j,P i j→i∈C.U→j∈C.U)
    (hQ:∀i j,P (C.embed i) (C.embed j)→Q i j)
    (hz:∀i j,P i j→z i<z j) (hw:∀i j,Q i j→w i<w j):
    ∀i j,P i j→C.extend z w i<C.extend z w j:=by
  intro i j h
  cases hi:C.keep i <;> cases hj:C.keep j
  · rcases C.none_in_blocks hi with hD|hU <;> rcases C.none_in_blocks hj with hD'|hU'
    · rw [C.extend_D z w hD,C.extend_D z w hD'];exact hz _ _ h
    · exact C.D_below_U z w hD hU'
    · exact False.elim (C.disjoint_UD hU (hIdeal i j h hD'))
    · rw [C.extend_U z w hU,C.extend_U z w hU']
      have :=hz i j h
      omega
  · rcases C.none_in_blocks hi with hD|hU
    · exact C.D_below_keep z w hD hj
    · exact False.elim ((C.some_outside hj).2 (hFilter i j h hU))
  · rcases C.none_in_blocks hj with hD|hU
    · exact False.elim ((C.some_outside hi).1 (hIdeal i j h hD))
    · exact C.keep_below_U z w hi hU
  · rename_i i' j'
    apply (C.keep_order z w i j i' j' hi hj).mpr
    apply hw i' j'
    apply hQ i' j'
    rwa [C.back i i' hi,C.back j j' hj]

def rankCount {n:ℕ} (v:Fin n→ℕ) (e:Fin n):ℕ:=
  (Finset.univ.filter fun a=>v a<v e).card

theorem Cut.rank_D_lt {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (w:Fin m→ℕ)
    {e:Fin n} (he:e∈C.D):rankCount (C.extend z w) e<C.D.card:=by
  classical
  have hSub: (Finset.univ.filter fun a=>C.extend z w a<C.extend z w e)⊆C.D.erase e:=by
    intro i hi
    have hlt:C.extend z w i<C.extend z w e:=(Finset.mem_filter.mp hi).2
    apply Finset.mem_erase.mpr
    refine ⟨fun h=>by subst i;omega,?_⟩
    cases hki:C.keep i with
    | none=>
      rcases C.none_in_blocks hki with hD|hU
      · exact hD
      · exact False.elim (not_lt_of_gt (C.D_below_U z w he hU) hlt)
    | some i'=>
      exact False.elim (not_lt_of_gt (C.D_below_keep z w he hki) hlt)
  have hle:=Finset.card_le_card hSub
  rw [Finset.card_erase_of_mem he] at hle
  have hpos:0<C.D.card:=Finset.card_pos.mpr ⟨e,he⟩
  unfold rankCount
  omega

theorem Cut.rank_U_ge {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (w:Fin m→ℕ)
    {e:Fin n} (he:e∈C.U):C.D.card+m≤rankCount (C.extend z w) e:=by
  classical
  have hSub:C.Uᶜ⊆(Finset.univ.filter fun a=>C.extend z w a<C.extend z w e):=by
    intro i hi
    have hU:i∉C.U:=Finset.mem_compl.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    cases hki:C.keep i with
    | none=>
      rcases C.none_in_blocks hki with hD|hU'
      · exact C.D_below_U z w hD he
      · contradiction
    | some i'=>
      exact C.keep_below_U z w hki he
  have hle:=Finset.card_le_card hSub
  rw [Finset.card_compl,Fintype.card_fin] at hle
  have hc:=C.card
  unfold rankCount
  omega

theorem Cut.rank_keep {n m:ℕ} (C:Cut n m) (z:Fin n→ℕ) (w:Fin m→ℕ)
    {e:Fin n} {j:Fin m} (he:C.keep e=some j):
    rankCount (C.extend z w) e=C.D.card+rankCount w j:=by
  classical
  let T:=Finset.univ.filter (fun a:Fin m=>w a<w j)
  have hDis:Disjoint C.D (T.image C.embed):=Finset.disjoint_left.mpr (by
    intro s hs hM
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hM
    exact (C.some_outside (C.ret a)).1 hs)
  have hSet:(Finset.univ.filter fun i=>C.extend z w i<C.extend z w e)=C.D∪T.image C.embed:=by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    cases hki:C.keep i with
    | none=>
      have hIm:i∉T.image C.embed:=by
        intro hh
        obtain ⟨a,ha,hea⟩:=Finset.mem_image.mp hh
        rw [←hea,C.ret a] at hki
        contradiction
      rcases C.none_in_blocks hki with hD|hU
      · simp [hD,C.D_below_keep z w hD he]
      · simp [C.disjoint_UD hU,hIm,not_lt_of_gt (C.keep_below_U z w he hU)]
    | some i'=>
      rw [C.keep_order z w i e i' j hki he]
      have hD: i∉C.D := (C.some_outside hki).1
      simp only [hD,false_or]
      constructor
      · intro h
        exact Finset.mem_image.mpr ⟨i',by simp [T,h],C.back _ _ hki⟩
      · intro hh
        obtain ⟨a,ha,hea⟩:=Finset.mem_image.mp hh
        have hEq:a=i':=by
          have hR:=C.ret a
          rw [hea,hki] at hR
          exact (Option.some.inj hR).symm
        subst a
        exact (Finset.mem_filter.mp ha).2
  unfold rankCount
  rw [hSet,Finset.card_union_of_disjoint hDis,Finset.card_image_of_injective _ C.embed_injective]

#print axioms Cut.fixed_order
#print axioms Cut.extend_respects
#print axioms Cut.rank_D_lt
#print axioms Cut.rank_U_ge
#print axioms Cut.rank_keep
end SelectionProjection

namespace SelectionProjection

/-- Adversarial prefix/suffix transfer theorem for arbitrary finite
comparison selection. Rank k is zero-based. D must be a lower ideal,
U an upper ideal. X,Y are respectively the deleted lower/upper
keys lacking an initial successor/predecessor outside the opposite
deleted block. The projected comparison tree is correct on the
retained poset and saves at least |X|+|Y| comparisons on every input.
No symmetry, no numeric search oracle and no finite-size restriction. -/
theorem Cut.adversarial_projection {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) (t:Tree n)
    (z:Fin n→ℕ) (hz:Function.Injective z) (hzP:∀i j,P i j→z i<z j)
    (hIdeal:∀i j,P i j→j∈C.D→i∈C.D)
    (hFilter:∀i j,P i j→i∈C.U→j∈C.U)
    (hQ:∀i j,P (C.embed i) (C.embed j)→Q i j)
    (k b:ℕ) (hk:C.D.card≤k) (hk':k<C.D.card+m)
    (X Y:Finset (Fin n)) (hXD:X⊆C.D) (hYU:Y⊆C.U)
    (hNoLower:∀x∈X,∀y,P x y→y∈C.U)
    (hNoUpper:∀x∈Y,∀y,P y x→y∈C.D)
    (fallback:Fin m) (hT:selectsWithin t P k b):
    selectsWithin (t.project C.keep fallback (C.fixed z)) Q (k-C.D.card) (b-(X.card+Y.card)):=by
  apply transfer_of_extensions t P Q k (k-C.D.card) b C.D C.U X Y hXD hYU hNoLower hNoUpper C.keep fallback (C.fixed z) _ hT
  · intro w hw hW
    refine ⟨C.extend z w,C.extend_injective hz hw,C.extend_respects P Q z w hIdeal hFilter hQ hzP hW,
      C.keep_order z w,C.fixed_order z w,?_⟩
    intro e he
    change rankCount (C.extend z w) e=k at he
    cases hke:C.keep e with
    | none=>
      rcases C.none_in_blocks hke with hD|hU
      · have hh:=C.rank_D_lt z w hD
        omega
      · have hh:=C.rank_U_ge z w hU
        omega
    | some j=>
      have hR:=C.rank_keep z w hke
      refine ⟨fun x hx=>C.D_below_keep z w hx hke,fun y hy=>C.keep_below_U z w hke hy,j,by rfl,?_⟩
      change rankCount w j=k-C.D.card
      omega
  · intro i hi
    rcases hi with hD|hU
    · exact C.keep_none_D hD
    · exact C.keep_none_U hU

#print axioms Cut.adversarial_projection
end SelectionProjection
